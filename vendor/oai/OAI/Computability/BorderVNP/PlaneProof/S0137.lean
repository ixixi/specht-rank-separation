module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0126
public import OAI.Computability.BorderVNP.PlaneProof.S0127
public import OAI.Computability.BorderVNP.PlaneProof.S0128
public import OAI.Computability.BorderVNP.PlaneProof.S0110

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamContractionWireScale

/-! # Sublinear interior width of the actual successor and paired-record topology

Each logical input-memory word or instruction probe uses two slots. A height
`clog 2 (2H)` therefore accommodates three blocks of header plus one of instructions in
`4·2^e` slots. The physical sorter width has one extra bit for the read/write ordinal.
Both effects and both possible virtual blocks fit a single uniform little-o estimate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Wires

open TeamScales TeamTapeInputRoute Filter

/-- Physical bucket exponent for doubled read/write slots. -/
abbrev sortExponent (H : ℕ) := Nat.clog 2 (2*H)

/-- Room for the two slots of every initialization and execution probe at a processor. -/
theorem paired_slots_fit (H : ℕ) : 2*(3*H+H) ≤ 4*2^sortExponent H := by
  calc
    _ = 4*(2*H) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)

private theorem index_width {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    Nat.clog 2 r+1 ≤ logWidth r n := by
  have hd : Nat.clog 2 (2*r) = Nat.clog 2 r+1 := by
    rw [Nat.clog_of_two_le (by decide) (by omega),show (2*r+2-1)/2 = r by omega]
  rw [← hd]
  have he : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  rw [he]
  exact Nat.clog_mono_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hn))

/-- All register-frame, comparator and boundary bits counted at their true physical
width, including the actual global zero clamps. -/
theorem innerWidth_bound {r n H : ℕ} (hr : 0 < r) (hn : 0 < n) (hH : 0 < H) (k D : ℕ) :
    let B := logWidth r n ^ D
    innerWidth r k B (sortExponent H) (B+1) ≤ (2*k+686)*H*logWidth r n^(D+2) := by
  intro B
  let L := logWidth r n
  let V := H*B*L^2
  have hd := index_width hr hn
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hB : 1 ≤ B := Nat.one_le_pow _ _ hL
  have hsq : 1 ≤ L^2 := Nat.one_le_pow _ _ hL
  have hb : B ≤ V := (Nat.le_mul_of_pos_left _ hH).trans (Nat.le_mul_of_pos_right _ hsq)
  have hp : 2^sortExponent H ≤ 4*H := (TeamSorting.padding_lt_twice (show 0 < 2*H by omega)).le.trans_eq (by ring)
  have choose : (Nat.clog 2 r+1).choose 2 ≤ L^2 := by
    rw [Nat.choose_two_right,pow_two]
    exact (Nat.div_le_self ..).trans (Nat.mul_le_mul hd (by dsimp [L]; omega))
  have hs : comparisonSize (Nat.clog 2 r) (sortExponent H) (B+1) ≤ 320*V := by
    calc
      _ ≤ 40*(4*H)*(2*B)*L^2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) (by omega)) choose
      _ = _ := by unfold V; ring
  have hf : frameWidth k B ≤ (k+3)*V := by
    change 1+(k+2)*B ≤ (k+3)*V
    rw [show (k+3)*V = (k+2)*V+V by ring]
    have hmul := Nat.mul_le_mul_left (k+2) hb
    omega
  have he : (2*k+686)*H*logWidth r n^(D+2) = (2*k+686)*V := by
    unfold V B L; rw [pow_add]; ring
  rw [he]
  unfold innerWidth
  rw [show (2*k+686)*V = 2*((k+3)*V)+680*V by ring]
  omega

/-- The actual interior-slot count is `o(n)`: one positive team-size exponent works for
every constant multiple of this precise layout, uniformly over all positive teams of
size at most `2^(n^ω)`. -/
theorem eventually_innerWidth (k D : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r →
      (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ω) →
      c*innerWidth r k (logWidth r n^D) (sortExponent (block ξ n)) (logWidth r n^D+1) ≤ n := by
  obtain ⟨ω,hω,hpoly⟩ := eventually_sorting_links (D+2) hξ
  refine ⟨ω,hω,fun c => ?_⟩
  filter_upwards [hpoly (c*(2*k+686)), eventually_ge_atTop 1] with n hcap hn
  intro r hr hrmax
  have hH : 0 < block ξ n := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using
      Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n : ℝ)) (show 0 ≤ 1-ξ/3 by linarith)
  refine (Nat.mul_le_mul_left c (innerWidth_bound hr hn hH k D)).trans ?_
  simpa only [Nat.mul_assoc] using hcap r hr hrmax

end TeamContraction.Wires

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteChunkSchedule

/-!
# Complete charged-block schedules for a finite signed RAM

A row begins on a live frame decoded from the shared predecessor, or propagates
an already accepted halt. A live row executes actual finite-PC charged events,
then tests the next opcode against its residual clock. Over a complete locally
accepting RAM path these row conditions are equivalent to the paper's greedy
partition together with its canonical word-sized handoff chain.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamLocalClock

variable {w p r k a : ℕ}

/-- Initial local and global countdowns installed from a decoded elapsed timestamp. -/
def blockWindow (H limit elapsed cap : Word w) : Window w :=
  ⟨H, packed w (limit.val - elapsed.val), elapsed, cap⟩

theorem blockWindow_total (H limit elapsed cap : Word w) (ht : elapsed ≤ limit) :
    limit.val = (blockWindow H limit elapsed cap).elapsed.val + (blockWindow H limit elapsed cap).global.val := by
  change limit.val = elapsed.val + (packed w (limit.val - elapsed.val)).val
  have h : elapsed.val ≤ limit.val := ht
  rw [packed_val (lt_of_le_of_lt (Nat.sub_le _ _) limit.isLt)]; omega

private theorem blockWindow_safe (H limit elapsed cap : Word w) (ht : elapsed ≤ limit) :
    (blockWindow H limit elapsed cap).Safe := by
  unfold Window.Safe
  rw [← blockWindow_total H limit elapsed cap ht]
  exact limit.isLt

/-- A local row with its actual finite-PC run and observed end exit. The tail determines
which next opcode the greedy test must inspect. -/
def ChargedRow (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a)
    (H limit cap : Word w) (input : Frame w r) (es tail : List (TeamRAM.Event w)) (output : Frame w r) : Prop :=
  match input with
  | .accepted elapsed => es = [] ∧ elapsed ≤ limit ∧ output = .accepted elapsed
  | .live word regs elapsed =>
    elapsed ≤ limit ∧ ∃ (pc : Fin p) (z : TeamOpcode.State w p r) (fin : Window w),
      word = packed w pc.val ∧
      Chunk (P.fetch pub lib) ⟨pc,regs⟩ (blockWindow H limit elapsed cap) es z fin ∧
      TeamLocalClock.Loop.result P pub z fin.block fin.global fin.elapsed fin.cap = (chunkExit tail z, fin.bank pub z) ∧
      output = Finish.frame (chunkMode tail z) z.reg fin.elapsed

/-- All rows of the actual native finite-PC schedule with one transmitted frame at each end. -/
def ChargedRows (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a)
    (H limit cap : Word w) : Frame w r → List (List (TeamRAM.Event w)) → List (Frame w r) → Prop
  | _, [], fs => fs = []
  | _, _ :: _, [] => False
  | f, es::rows, next::fs => ChargedRow P pub lib H limit cap f es rows.flatten next ∧
    ChargedRows P pub lib H limit cap next rows fs

private theorem accept_of_exit (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (z : TeamOpcode.State w p r) (fin : Window w)
    (accept : (TeamLocalClock.Loop.result P pub z fin.block fin.global fin.elapsed fin.cap).1 = .accepted) :
    P.fetch pub lib z = .accept := by
  apply (accept_iff P pub lib z).mpr
  cases h : TeamLocalClock.Loop.kind P z.pc with
  | accept => rfl
  | reject => simp [TeamLocalClock.Loop.result, h] at accept
  | ordinary =>
    cases hd : decision fin.block.val fin.global.val 0 <;>
      simp [TeamLocalClock.Loop.result, h, TeamLocalClock.Loop.afterGuard, hd] at accept
  | burst j =>
    by_cases size : z.reg j ≤ fin.cap
    · cases hd : decision fin.block.val fin.global.val (z.reg j).val <;>
        simp [TeamLocalClock.Loop.result, h, size, TeamLocalClock.Loop.afterGuard, hd] at accept
    · simp [TeamLocalClock.Loop.result, h, size] at accept

/-- Propagating an accepted status forces every subsequent block to be empty. -/
theorem ChargedRows.empty_halted {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap elapsed : Word w}
    {rows : List (List (TeamRAM.Event w))} {frames : List (Frame w r)}
    (hs : ChargedRows P pub lib H limit cap (.accepted elapsed) rows frames) : rows.flatten = [] := by
  induction rows generalizing frames with
  | nil => rfl
  | cons es rest ih =>
    cases frames with
    | nil => exact False.elim hs
    | cons f fs =>
      obtain ⟨rfl,_,rfl⟩ := hs.1
      simpa only [List.flatten_cons, List.nil_append] using ih hs.2

/-- Physical rows recover the whole finite-PC local path by concatenating the actual
charged chunks across the shared PC/register frames. No row is given the validity
of a future native path. -/
theorem ChargedRows.local_live {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap elapsed : Word w} {s : TeamOpcode.State w p r}
    {rows : List (List (TeamRAM.Event w))} {frames : List (Frame w r)}
    (hs : ChargedRows P pub lib H limit cap (.live (packed w s.pc.val) s.reg elapsed) rows frames)
    (fits : p ≤ 2^w) (ne : rows ≠ []) : TeamRAM.Local (P.fetch pub lib) s rows.flatten := by
  induction rows generalizing s elapsed frames with
  | nil => contradiction
  | cons es rest ih =>
    cases frames with
    | nil => exact False.elim hs
    | cons next fs =>
      obtain ⟨entry,regs⟩ := s
      obtain ⟨_,pc,z,fin,hw,run,close,rfl⟩ := hs.1
      have eq : entry = pc := by
        apply Fin.ext
        simpa only [packed_val (entry.isLt.trans_le fits), packed_val (pc.isLt.trans_le fits)] using congrArg Fin.val hw
      subst pc
      apply run.append_local
      cases hh : rest.flatten with
      | nil =>
        have hc := congrArg Prod.fst close
        simp only [chunkExit, hh, List.isEmpty_nil, ite_true] at hc
        exact accept_of_exit P pub lib z fin hc
      | cons e xs =>
        have tail := hs.2
        simp only [chunkMode, hh, List.isEmpty_cons, Bool.false_eq_true, ite_false, Finish.frame] at tail
        have nrest : rest ≠ [] := by rintro rfl; simp at hh
        rw [← hh]
        exact ih tail nrest

/-- A checked row followed by the checked remainder is greedy and its actual serialized
result equals the word-PC successor. The lookahead comes from that shared successor's
physical rows, or from the current physical accept instruction at the end. -/
theorem ChargedRow.spec {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {f next : Frame w r} {es : List (TeamRAM.Event w)}
    {rest : List (List (TeamRAM.Event w))} {frames : List (Frame w r)}
    (h : ChargedRow P pub lib H limit cap f es rest.flatten next)
    (tail : ChargedRows P pub lib H limit cap next rest frames) (fit : p ≤ 2^w)
    (bound : ∀ e ∈ rest.flatten, e.action.extra ≤ cap.val) :
    Team.MaximalBlock (fun e => e.action.extra) H.val es rest.flatten ∧
      nextFrame (Model.wordFetch P pub lib) limit f es = some next := by
  cases f with
  | accepted t =>
    obtain ⟨rfl,ht,rfl⟩ := h
    simp [tail.empty_halted, Team.MaximalBlock, RAMBuckets.cost, nextFrame, ht]
  | live word regs elapsed =>
    obtain ⟨ht,pc,z,fin,rfl,run,hclose,rfl⟩ := h
    have safe := blockWindow_safe H limit elapsed cap ht
    have same := (run.clock safe).2.2.2.2.2.2
    have localPath : TeamRAM.Local (P.fetch pub lib) z rest.flatten := by
      cases hh : rest.flatten with
      | nil =>
        have hc := congrArg Prod.fst hclose
        simp only [chunkExit, hh, List.isEmpty_nil, ite_true] at hc
        exact accept_of_exit P pub lib z fin hc
      | cons e xs =>
        simp only [chunkMode, hh, List.isEmpty_cons, Bool.false_eq_true, ite_false, Finish.frame] at tail
        rw [← hh]
        exact tail.local_live fit (by rintro rfl; simp at hh)
    exact ⟨(run.close_iff_maximal localPath safe (fun e he => same ▸ bound e he)).mp hclose,
      run.nextFrame localPath fit limit (blockWindow_total H limit elapsed cap ht)⟩

/-- A checked schedule induces the greedy partition and the canonical shared frame chain. -/
theorem ChargedRows.spec {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {f : Frame w r} {rows : List (List (TeamRAM.Event w))}
    {fs : List (Frame w r)} (hs : ChargedRows P pub lib H limit cap f rows fs) (fit : p ≤ 2^w)
    (bound : ∀ e ∈ rows.flatten, e.action.extra ≤ cap.val) :
    Team.ValidBlocks (fun e => e.action.extra) H.val rows ∧ Chain (Model.wordFetch P pub lib) limit f rows fs := by
  induction rows generalizing f fs with
  | nil => exact ⟨trivial, hs⟩
  | cons es rest ih =>
    cases fs with
    | nil => exact False.elim hs
    | cons next tail =>
      have bb (e) (he : e ∈ rest.flatten) := bound e (List.mem_append_right es he)
      obtain ⟨hmax,hnext⟩ := hs.1.spec hs.2 fit bb
      obtain ⟨hblocks,hchain⟩ := ih hs.2 bb
      exact ⟨⟨hmax,hblocks⟩,hnext,hchain⟩

private theorem exists_rows (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w)
    (s : TeamOpcode.State w p r) (elapsed : Word w) (input : Frame w r)
    (hin : input = .live (packed w s.pc.val) s.reg elapsed ∨ (P.fetch pub lib s = .accept ∧ input = .accepted elapsed))
    (rows : List (List (TeamRAM.Event w))) (path : TeamRAM.Local (P.fetch pub lib) s rows.flatten)
    (bounds : ∀ e ∈ rows.flatten, e.action.extra ≤ cap.val) (time : elapsed.val + cost rows.flatten ≤ limit.val)
    (greedy : Team.ValidBlocks (fun e => e.action.extra) H.val rows) :
    ∃ fs, ChargedRows P pub lib H limit cap input rows fs := by
  induction rows generalizing s elapsed input with
  | nil => exact ⟨[],rfl⟩
  | cons es rest ih =>
    change elapsed.val + cost (es ++ rest.flatten) ≤ limit.val at time
    rw [show cost (es ++ rest.flatten) = cost es + cost rest.flatten from RAMBuckets.cost_append ..] at time
    have ht : elapsed ≤ limit := show elapsed.val ≤ limit.val by omega
    have bb (e) (he : e ∈ rest.flatten) := bounds e (List.mem_append_right es he)
    rcases hin with rfl | ⟨ha,rfl⟩
    · let c := blockWindow H limit elapsed cap
      have hc := blockWindow_total H limit elapsed cap ht
      have safe := blockWindow_safe H limit elapsed cap ht
      obtain ⟨z,fin,run,valid⟩ := chunk_of_prefix (c := c) path
        (fun e he => bounds e (List.mem_append_left _ he)) greedy.1.1
        (by change cost es ≤ (packed w (limit.val-elapsed.val)).val; rw [packed_val (lt_of_le_of_lt (Nat.sub_le _ _) limit.isLt)]; omega) safe
      obtain ⟨_,_,_,_,_,clock,capEq⟩ := run.clock safe
      have localBurst (e) (he : e ∈ rest.flatten) : e.action.extra ≤ fin.cap.val := capEq ▸ bb e he
      have finish := (run.close_iff_maximal valid safe localBurst).mpr greedy.1
      let next := Finish.frame (chunkMode rest.flatten z) z.reg fin.elapsed
      have hrow : ChargedRow P pub lib H limit cap (.live (packed w s.pc.val) s.reg elapsed) es rest.flatten next :=
        ⟨ht,s.pc,z,fin,rfl,run,finish,rfl⟩
      have cont : next = .live (packed w z.pc.val) z.reg fin.elapsed ∨
          (P.fetch pub lib z = .accept ∧ next = .accepted fin.elapsed) := by
        cases hh : rest.flatten with
        | nil => exact Or.inr ⟨by rw [hh] at valid; exact valid, by simp [next, chunkMode, hh, Finish.frame]⟩
        | cons => exact Or.inl (by simp [next, chunkMode, hh, Finish.frame])
      obtain ⟨fs,hfs⟩ := ih z fin.elapsed next cont valid bb
        (by rw [clock]; change elapsed.val + cost es + cost rest.flatten ≤ limit.val; omega) greedy.2
      exact ⟨next::fs,hrow,hfs⟩
    · have empty : es ++ rest.flatten = [] := by
        cases he : es ++ rest.flatten with
        | nil => rfl
        | cons e xs =>
          change TeamRAM.Local (P.fetch pub lib) s (es ++ rest.flatten) at path
          rw [he] at path
          have h := path.1
          simp [ha, TeamRAM.Instr.action] at h
      obtain ⟨rfl,htail⟩ := List.append_eq_nil_iff.mp empty
      have cont : TeamRAM.Local (P.fetch pub lib) s rest.flatten := by rw [htail]; exact ha
      obtain ⟨fs,hfs⟩ := ih s elapsed (.accepted elapsed) (Or.inr ⟨ha,rfl⟩) cont bb
        (by simpa only [htail, cost, RAMBuckets.cost, Nat.add_zero] using (show elapsed.val ≤ limit.val from ht)) greedy.2
      exact ⟨.accepted elapsed::fs,⟨rfl,ht,rfl⟩,hfs⟩

/-- For any locally accepting, burst- and time-bounded complete path, every proposed
partition and proposed list of frames are accepted by the finite-PC charged rows exactly
when the partition is greedy and the full-word chain accepts those same frames. -/
theorem chargedRows_iff (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w) (fit : p ≤ 2^w)
    (s : TeamOpcode.State w p r) (rows : List (List (TeamRAM.Event w))) (fs : List (Frame w r))
    (path : TeamRAM.Local (P.fetch pub lib) s rows.flatten) (bounds : ∀ e ∈ rows.flatten, e.action.extra ≤ cap.val)
    (time : cost rows.flatten ≤ limit.val) :
    ChargedRows P pub lib H limit cap (initial (packed w s.pc.val) s.reg) rows fs ↔
      Team.ValidBlocks (fun e => e.action.extra) H.val rows ∧
      Chain (Model.wordFetch P pub lib) limit (initial (packed w s.pc.val) s.reg) rows fs := by
  refine ⟨fun h => h.spec fit bounds, ?_⟩
  rintro ⟨hg,hc⟩
  obtain ⟨fs',hs⟩ := exists_rows P pub lib H limit cap s 0 _ (Or.inl rfl) rows path bounds (by simpa using time) hg
  obtain rfl := chain_unique _ _ (hs.spec fit bounds).2 hc
  exact hs

end TeamSite

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteRun

/-! # Replaying a complete charged RAM event in the physical instruction loop

Starting at a fetch label, the finite processor charges its real countdown,
executes the complete native callback and restores the instruction boundary.
Its only new record bytes and consumed choices are precisely those specified
by the native event.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape TeamPrivateFragment TeamTapeHandoff
open BurstRAM (Word wordBits)
open RAMSerialization (WordRecord)
open TeamRAM (Event)
open TeamEventRecords (physicalSlots)

variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}

/-- Uniform cost of fetching, charging, executing and clearing one callback. -/
def instructionBudget (w m g fuel q : ℕ) : ℕ :=
  1050*(w+1)^2 + Work.eventBudget w m g fuel q + (w+1)

/-- Complete sequence of physically stored slots from a chronological list of events. -/
abbrev chunkSlots (t : ℕ) (es : List (Event w)) := TeamEventRecords.historySlots t es

/-- The sort buffer uses two records per logical probe, within its reserved ticks. -/
theorem slots_length_le (t : ℕ) (e : Event w) : (physicalSlots t e).length ≤ 2*(1+e.action.extra) := by
  have pairs {v : ℕ} (xs : List (TeamRecords.Record (Word v))) :
      (xs.flatMap TeamRecords.pair).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, ih]
      change 2+2*xs.length = 2*(xs.length+1); omega
  simp only [physicalSlots, TeamEventRecords.physicalFields, List.length_map, pairs]
  apply Nat.mul_le_mul_left
  simp only [TeamEventRecords.eventFields, List.length_zipWith, TeamEventRecords.access_length]
  cases e.action with
  | ordinary x => cases x <;> simp [TeamTranscript.Action.extra]
  | burst x q => simp [TeamTranscript.Action.extra]

private theorem old_length_le {S : Type*} (i : TeamRAM.Instr w S) (e : Event w) (s : S)
    (act : i.action = some e.action) (go : i.advance e.choices e.old = some (s,e.sign)) :
    e.old.length ≤ 1+e.action.extra := by
  rw [← TeamEventRecords.arity_of_advance i e s act go 0, TeamEventRecords.access_length]
  cases e.action with
  | ordinary x => cases x <;> simp [TeamTranscript.Action.extra]
  | burst x q => simp [TeamTranscript.Action.extra]

private theorem charged_result (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (M : TeamOpcode.Macros w a) (s : TeamOpcode.State w p r) (c : Window w) (e : Event w)
    (act : (P.fetch pub M s).action = some e.action) (cap : e.action.extra ≤ c.cap.val)
    (fits : c.Fits e.action.extra) :
    TeamLocalClock.Loop.result P pub s c.block c.global c.elapsed c.cap =
      (.callback (TeamOpcode.prepare P pub s).1,
       (c.charge e.action.extra).callbackBank pub (TeamOpcode.prepare P pub s).2.reg c.first) := by
  let q := opcodeBurst P s
  have hq : q.val = e.action.extra := opcodeBurst_eq P pub M s _ act
  have gate : decision c.block.val c.global.val q.val = .execute := (decision_execute_iff ..).2 (hq ▸ fits)
  rw [result_action P pub M s c _ act cap, TeamLocalClock.Loop.afterGuard, gate]
  change (TeamLocalClock.Loop.Exit.callback _, TeamLocalClock.banks _ _ _ _ _) = _
  rw [Prod.mk.injEq, and_iff_right rfl]
  funext u
  obtain ⟨persist,writes⟩ := prepared_clean P pub s
  cases u with
  | isa j => simp [TeamLocalClock.banks, Window.callbackBank, ISA.configBank, persist, writes]
  | meter j => simp [TeamLocalClock.banks, Window.callbackBank, Window.charge, ← hq, q]
  | stamp | copyScratch | maxBurst => rfl

/-- Clearing a callback timestamp restores the actual canonical fetch bank, with the
returned register state and already charged countdowns. -/
theorem reset_clock (c : Window w) (pub : Fin k → Word w) (s : TeamOpcode.State w p r) (tick : Word w)
    {d : ℕ} (b : Stacks (Port r k d)) (h : b ∘ Port.clock = c.callbackBank pub s.reg tick) :
    Function.update b (.clock .stamp) [] ∘ Port.clock = c.bank pub s := by
  funext u
  by_cases hu : u = .stamp
  · subst u; simp [Window.bank, TeamLocalClock.bank, TeamLocalClock.banks]
  · have ne : (Port.clock u : Port r k d) ≠ .clock .stamp := fun e => hu (Port.clock.inj e)
    rw [Function.comp_apply, Function.update_of_ne ne, show b (.clock u) = c.callbackBank pub s.reg tick u from congrFun h u]
    cases u <;> first | rfl | contradiction

/-- One full charged native instruction, with no hidden choices in dispatch or reset.
The output is ready for any subsequent instruction on the same bank. -/
theorem event_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (fuel : ℕ)
    (pub : Fin k → Word w) (s next : TeamOpcode.State w p r) (c : Window w) (sg : Option Bool)
    (e : Event w) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g))) (rest : List Bool)
    (safe : c.Safe) (fits : c.Fits e.action.extra) (cap : e.action.extra ≤ c.cap.val)
    (act : (P.fetch pub (fun j => (lib j).eval fuel) s).action = some e.action)
    (go : (P.fetch pub (fun j => (lib j).eval fuel) s).advance e.choices e.old = some (next,e.sign))
    (clock : base ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs base)
    (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ n out, n ≤ instructionBudget w m g fuel e.action.extra ∧
      StackRuns (replay (Loop.code P lib)) n (.clock sg (.enter s.pc),eventBits e++rest) base
        (.clock (Loop.times sg (signBit e.sign)) (.enter next.pc),rest) out ∧
      Work.Ready hw H (rs++physicalSlots (c.elapsed.val+1) e) out ∧
      out ∘ Port.clock = (c.charge e.action.extra).bank pub next ∧
      (rs++physicalSlots (c.elapsed.val+1) e).length + 2*(c.charge e.action.extra).block.val ≤ 4*H := by
  let M : TeamOpcode.Macros w a := fun j => (lib j).eval fuel
  let prep := TeamOpcode.prepare P pub s
  let win := c.charge e.action.extra
  let ticks := c.first
  let cb := win.callbackBank pub prep.2.reg ticks
  let mid := installStacks Port.clock base cb
  have cr := charged_result P pub M s c e act cap fits
  obtain ⟨n,hn,guard⟩ := Loop.clock_run P lib sg pub s c.block c.global c.elapsed c.cap safe base clock (eventBits e++rest)
  rw [cr] at guard
  have cm : mid ∘ Port.clock = cb := funext fun u => installStacks_at (fun _ _ he => Port.clock.inj he) ..
  rw [← TeamOpcode.prepare_action] at act go
  have first := c.first_val safe fits
  obtain ⟨hblock,_,htime,hs⟩ := c.charged_values e.action.extra safe fits
  have tickBound : ticks.val+e.action.extra ≤ 2^w := by
    have he := (c.charge e.action.extra).elapsed.isLt
    change c.first.val + _ ≤ _; rw [first]; omega
  have count := old_length_le _ _ _ act go
  have room := fits.1
  obtain ⟨t,b,ht,callback,hr,cbank⟩ := Work.callback_run P lib fuel sg prep.1 prep.2 e next win ticks pub
    (ready.installClock cb) cm act go cap tickBound (by omega) rest
  have reset := Loop.reset_run P lib (Loop.times sg (signBit e.sign)) next.pc b rest
  have tickLen : (b (.clock .stamp)).length = w := (congrArg List.length (congrFun cbank .stamp)).trans (BurstRAM.length_wordBits _)
  rw [tickLen] at reset
  rw [show ticks.val = c.elapsed.val+1 from first] at hr
  refine ⟨_,_,Nat.add_le_add_right (Nat.add_le_add hn ht) _, (guard.trans callback).trans reset,hr.reset,
    reset_clock win pub next ticks b cbank,?_⟩
  rw [List.length_append,hblock]
  have hlen := slots_length_le (c.elapsed.val+1) e
  omega

end TeamSite

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteSupply

/-! # Finite processor executions on arbitrary choice supplies

One local processor follows its signed RAM instructions until acceptance, greedy
handoff or rejection. Every successful instruction reduces the local countdown
by at least one. This gives a finite execution on every infinite choice supply,
including branches of signed private routines that return zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape BurstRAM TeamSiteEvents TeamSiteChoices

variable {Q Γ : Type} {w p r k a m g : ℕ}

/-- End of a processor's local execution. A handoff retains the final state's PC. -/
inductive Verdict where
  | accepted | handoff | reject
  deriving DecidableEq

/-- Exact guarded instruction history for a single processor on one branch supply.
The final state/window are the ones reached after the listed successful events. -/
inductive Run (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) :
    TeamOpcode.State w p r → Window w → Supply → List (TeamRAM.Event w) →
    TeamOpcode.State w p r → Window w → Verdict → Prop
  | accept {s c supply} (terminal : exit P pub s c = .accepted) :
      Run P pub lib fuel s c supply [] s c .accepted
  | handoff {s c supply} (refused : exit P pub s c = .handoff s.pc) :
      Run P pub lib fuel s c supply [] s c .handoff
  | rejectGuard {s c supply} (refused : exit P pub s c = .reject) :
      Run P pub lib fuel s c supply [] s c .reject
  | rejectCallback {s c supply} (admit : exit P pub s c = .callback (TeamOpcode.prepare P pub s).1)
      (failed : decode P pub lib fuel s c supply = none)
      (reason : Invalid (TeamOpcode.prepare P pub s).2 (TeamOpcode.prepare P pub s).1) :
      Run P pub lib fuel s c supply [] s c .reject
  | cons {s c supply z es last fin verdict}
      (admit : exit P pub s c = .callback (TeamOpcode.prepare P pub s).1)
      (decoded : decode P pub lib fuel s c supply = some z)
      (fits : c.Fits z.event.action.extra)
      (tail : Run P pub lib fuel z.state (c.charge z.event.action.extra) (drop supply z.bits.length) es last fin verdict) :
      Run P pub lib fuel s c supply (z.event::es) last fin verdict

/-- The generated prepared event agrees with the original RAM fetch and its advance.
The next processor instruction gets the suffix following the complete event spelling. -/
theorem decode_iff (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (s : TeamOpcode.State w p r) (c : Window w)
    (supply : Supply) (z : Next w p r) :
    decode P pub lib fuel s c supply = some z ↔
      (P.fetch pub (macros lib fuel) s).action = some z.event.action ∧
      (P.fetch pub (macros lib fuel) s).advance z.event.choices z.event.old = some (z.state,z.event.sign) ∧
      z.event.action.extra ≤ c.cap.val ∧ Prefix supply z.bits := by
  rw [decode, generate_iff, TeamOpcode.prepare_action]

/-- Every supplied stream has a finite local execution. The native private clock
is required only on word lists admitted by the processor's burst cap. -/
theorem exists_run (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (s : TeamOpcode.State w p r) (c : Window w)
    (supply : Supply) (safe : c.Safe)
    (bounded : ∀ j vs, vs.length ≤ c.cap.val → (lib j).bounded fuel (vs : List (Word w))) :
    ∃ es last fin verdict, Run P pub lib fuel s c supply es last fin verdict := by
  cases hg : exit P pub s c with
  | accepted => exact ⟨_,_,_,_,.accept hg⟩
  | reject => exact ⟨_,_,_,_,.rejectGuard hg⟩
  | handoff pc => obtain rfl := handoff_pc P pub s c pc hg; exact ⟨_,_,_,_,.handoff hg⟩
  | callback out =>
    obtain ⟨rfl, fits, _⟩ := callback_info P pub s c out hg
    cases hd : decode P pub lib fuel s c supply with
    | none => exact ⟨_,_,_,_,.rejectCallback hg hd (invalid_of_none P pub lib fuel s c supply hg hd bounded)⟩
    | some z =>
      obtain ⟨ha,_,_,_⟩ := (decode_iff ..).mp hd
      rw [opcodeBurst_eq P pub (macros lib fuel) s z.event.action ha] at fits
      have charged := c.charged_values z.event.action.extra safe fits
      obtain ⟨es,last,fin,v,tail⟩ := exists_run P pub lib fuel z.state (c.charge z.event.action.extra)
        (drop supply z.bits.length) charged.2.2.2 bounded
      exact ⟨_,last,fin,v,.cons hg hd fits tail⟩
termination_by c.block.val
decreasing_by
  rw [charged.1]
  have := fits.1
  omega

variable {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w} {lib : Fin a → Macro Q Γ m g}
  {fuel : ℕ} {s last : TeamOpcode.State w p r} {c fin : Window w} {supply : Supply}
  {es : List (TeamRAM.Event w)} {verdict : Verdict}

/-- The events before the terminal verdict form a genuine guarded signed RAM chunk. -/
theorem Run.chunk (run : Run P pub lib fuel s c supply es last fin verdict) :
    Chunk (P.fetch pub (macros lib fuel)) s c es last fin := by
  induction run with
  | accept | handoff | rejectGuard | rejectCallback => exact .nil ..
  | cons _ decoded fits _ ih =>
    obtain ⟨ha,hn,hcap,_⟩ := (decode_iff ..).mp decoded
    exact .cons ha hn fits hcap ih

/-- The successful instruction history consumes exactly one finite initial segment.
The terminating refusal or failure consumes no additional choices. -/
theorem Run.prefix (run : Run P pub lib fuel s c supply es last fin verdict) :
    Prefix supply (chunkBits es) := by
  induction run with
  | accept | handoff | rejectGuard | rejectCallback => rfl
  | cons _ decoded _ _ ih =>
    exact (prefix_append ..).mpr ⟨((decode_iff ..).mp decoded).2.2.2,ih⟩

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteEndpointReject

/-!
# Actual rejecting instruction-loop paths at a live processor

An explicit loop rejection is redirected to the invalid endpoint. An internal
callback may halt and reject at its own label. Both cases consume precisely the
loop's choice prefix, and neither can reach a verified zero-weight endpoint.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Endpoint

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamPrivateFragment TeamLocalClock TeamTapeHandoff

variable {w p r k a m g : ℕ} {Q Γ : Type}

/-- Redirect the explicit reject label, or retain an internal rejecting callback halt.
A verified zero-weight close is excluded by its observable close label. -/
theorem loop_terminal (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) (q : TeamSite.Loop.Label P Q m g) (h : TeamSite.Loop.code P lib q = .halt false)
    (bad : ∀ sg live, q ≠ .close sg live) (base : Stacks (Port r k (m*g))) (bits : List Bool) :
    ∃ t ≤ 1, ∃ z, StackRuns (replay (code P lib)) t (.loop last q,bits) base (z,bits) base ∧
      code P lib z = .halt false ∧ ∀ sg, z ≠ .done sg := by
  by_cases reject : q = .reject
  · subst q
    exact ⟨1,le_rfl,.invalid,loop_reject P lib last base bits,rfl,fun _ he => by contradiction⟩
  · refine ⟨0,Nat.zero_le _,.loop last q,.nil ..,?_,fun _ he => by contradiction⟩
    have row : code P lib (.loop last q) = (TeamSite.Loop.code P lib q).rename Port.site (Label.loop last) := by
      cases q with
      | reject => contradiction
      | close sg live => exact False.elim (bad sg live rfl)
      | _ => rfl
    rw [row,h]; rfl

/-- Decode the actual live incoming frame, replay the complete rejecting instruction
prefix and retain exactly its unused choices. The terminal is distinct from every
successful finish, including a zero-weight private return. -/
theorem live_reject (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) (fits : p ≤ 2^w) (pub : Fin k → Word w) (start : TeamOpcode.State w p r)
    (H limit elapsed max : Word w) (safe : elapsed ≤ limit) (suffix script rest : List Bool)
    (base : Stacks (Port r k (m*g)))
    (ready : base ∘ startup =
      Startup.input pub H limit max ((Frame.live (packed w start.pc.val) start.reg elapsed).bits ++ suffix))
    (steps : ℕ) (q : TeamSite.Loop.Label P Q m g) (final : Stacks (TeamSite.Port r k (m*g)))
    (run : StackRuns (replay (TeamSite.Loop.code P lib)) steps
      (.clock (some false) (.enter start.pc),script)
      (installStacks TeamSite.Port.clock (base ∘ Port.site)
        (TeamLocalClock.bank pub start H (packed w (limit.val-elapsed.val)) elapsed max)) (q,rest) final)
    (halt : TeamSite.Loop.code P lib q = .halt false) (bad : ∀ sg live, q ≠ .close sg live) :
    ∃ t ≤ Startup.budget r w + 1 + steps + 1, ∃ z out, StackRuns (replay (code P lib)) t
      (.startup last (Startup.entry p r),script) base (z,rest) out ∧ code P lib z = .halt false ∧
      (∀ sg, z ≠ .done sg) ∧ ∀ i, out (.site i) = final i := by
  let f := Frame.live (packed w start.pc.val) start.reg elapsed
  let decoded := Startup.decoded pub f H (packed w (limit.val-elapsed.val)) max suffix
  let mid := installStacks startup base decoded
  obtain ⟨t,ht,first⟩ := predecessor_run P lib last fits pub f H limit max suffix script base ready
  have hv : (packed w start.pc.val).val = start.pc.val := packed_val (lt_of_lt_of_le start.pc.isLt fits)
  have hl : TeamLocalClockPC.lookup p start.pc.val = .live start.pc := by
    simpa only [hv] using TeamLocalClockPC.lookup_packed start.pc fits
  simp only [f, Startup.result, Frame.elapsed, safe, ite_true, hl, afterStartup, Startup.remaining,
    hv, start.pc.isLt, and_self] at first
  have hmid := startup_site base pub start.pc (packed w start.pc.val) start.reg H
    (packed w (limit.val-elapsed.val)) elapsed max suffix
  have body := loop_segment P lib last run mid hmid
  obtain ⟨u,hu,z,hr,hz,distinct⟩ := loop_terminal P lib last q halt bad (installStacks Port.site mid final) rest
  exact ⟨t+steps+u,by omega,z,_,(first.trans body).trans hr,hz,distinct,
    fun i => installStacks_at (fun _ _ he => Port.site.inj he) mid final i⟩

end TeamSite.Endpoint

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenStaticRowCircuitCorrect

/-! # Coupling the Boolean row serializer to the sewn network

The numeric source data need only specify old cables present in the
directory. Terminal addresses are used only for charged matched prefixes.
The padding address is the actual reserved site for this candidate slot.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows.Serializer

open Crossing SeedIntervals CombiningStep Packing.Names
open scoped Classical

/-- Read the source or destination public site number or the width of an actual network cable. -/
def fieldAt {D N : ℕ} {P : Type*} {bits : P → ℕ} (L : Network D P bits)
    (sites : L.Site ↪ Fin N) (z : L.Edge) : Column → ℕ
  | .src => (sites (L.src z)).val
  | .dst => (sites (L.dst z)).val
  | .width => L.width z

variable {D m nSites nEdges nSeeds : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
variable (k : Fin 3) (r : Fin nEdges) (b : Band D) (flag : Flag → Bool) (v : Word → ℕ)

/-- Lookup data for one public candidate row, independent of the histogram branch. -/
structure Represents : Prop where
  /-- Occupancy of the old cable directory. -/
  occupied : flag .occupied = true ↔ r ∈ Set.range old
  /-- A cable is charged when its bin is present. -/
  charged : ∀ c, old c = r → flag .charged = (bin c).isSome
  /-- Orientation determines the terminal sign of each hook. -/
  orientation : ∀ c, old c = r → flag .positive = positive c
  /-- Public source site of the old cable. -/
  src : ∀ c, old c = r → v .oldSrc = (oldSite (p.layout.src c)).val
  /-- Public destination site of the old cable. -/
  dst : ∀ c, old c = r → v .oldDst = (oldSite (p.layout.dst c)).val
  /-- The span is the width of this band of the old cable. -/
  span : ∀ c, old c = r → v .span = (SeedIntervals.layout p.layout bin perm m).width (c,b)
  /-- The reserved padding-site address of this candidate. -/
  pad : v .pad = (siteRows e p oldSite seed (dummy (rowSlot (bandCandidate e nSeeds k r b)))).val
  /-- The two terminal addresses use the inverse direction permutation to recover the seed. -/
  terminal : ∀ c, old c = r → ∀ d, b = some (d,true) → ∀ a, bin c = some a → ∀ sign : Bool,
    v (if sign then .terminalPos else .terminalNeg) =
      (siteRows e p oldSite seed (.inr ⟨(perm d).symm a,.inr (.inl (d,sign))⟩)).val

/-- The numeric column at the candidate slot of the padded output on the given branch. -/
noncomputable abbrev paddedField (first : Fin D × Bool) (q : Counts e p bin perm) : Column → ℕ :=
  let L := (output e p bin perm positive first q).layout
  fieldAt (Packing.Names.layout L (outputRows e p bin perm positive first q old seed) dummy)
    (siteRows e p oldSite seed) (rowSlot (bandCandidate e nSeeds k r b))

variable {e p bin perm positive oldSite old seed dummy k r b flag v}

private theorem prefix_iff (b : Band D) : isPrefix b = true ↔ ∃ d, b = some (d,true) := by
  rcases b with _ | ⟨d,s⟩
  · simp [isPrefix]
  · cases s <;> simp [isPrefix]

/-- The Boolean enable bit detects membership in the range of the actual sewn output's names. -/
theorem Represents.enabled_iff
    (h : Represents e p bin perm positive oldSite old seed dummy k r b flag v) :
    enabled k (isPrefix b) flag = true ↔ bandCandidate e nSeeds k r b ∈ Set.range (edgeRows e p bin perm old seed) := by
  rw [bandCandidate_mem_iff]
  by_cases hr : r ∈ Set.range old
  · obtain ⟨c,rfl⟩ := hr
    have hch := h.charged c rfl
    have ho := h.occupied.mpr ⟨c,rfl⟩
    have hs : (c,b) ∈ (partition p.layout bin perm m).selected ↔ (bin c).isSome = true ∧ isPrefix b = true := by
      rw [selected_iff, prefix_iff]
    simp only [old.injective.eq_iff, exists_eq_left, hs, enabled, ho, Bool.true_and, hch]
    fin_cases k <;> cases (bin c).isSome <;> cases isPrefix b <;> decide
  · have hf : flag .occupied = false := by simpa only [Bool.not_eq_true] using h.occupied.not.mpr hr
    simp only [enabled,hf,Bool.false_and,Bool.false_eq_true,false_iff]
    exact fun ⟨c,hc,_⟩ => hr ⟨c,hc⟩

private theorem paddedField_occupied (first : Fin D × Bool) (q : Counts e p bin perm)
    (z : EdgeShape e p bin perm) (hz : edgeRows e p bin perm old seed z = bandCandidate e nSeeds k r b)
    (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A) (col : Column) :
    paddedField e p bin perm positive oldSite old seed dummy k r b first q col =
      fieldAt (output e p bin perm positive first q).layout (siteRows e p oldSite seed) z col := by
  let L := (output e p bin perm positive first q).layout
  let rows := outputRows e p bin perm positive first q old seed
  have hi : rowSlot (bandCandidate e nSeeds k r b) = slot L rows z := congrArg rowSlot hz.symm
  dsimp only [paddedField]
  rw [hi]
  cases col with
  | src => exact congrArg (fun v => (siteRows e p oldSite seed v).val) (src_slot L rows dummy z)
  | dst => exact congrArg (fun v => (siteRows e p oldSite seed v).val) (dst_slot L rows dummy z)
  | width => exact width_slot L rows dummy z

private theorem active_retained (h : Represents e p bin perm positive oldSite old seed dummy 2 r b flag v)
    (first : Fin D × Bool) (q : Counts e p bin perm) (c : p.layout.Edge) (hr : old c = r)
    (hn : (c,b) ∉ (partition p.layout bin perm m).selected) (col : Column) :
    activeWord 2 (flag .positive) v col = paddedField e p bin perm positive oldSite old seed dummy 2 r b first q col := by
  let z : {z : (SeedIntervals.layout p.layout bin perm m).Edge // z ∉ (partition p.layout bin perm m).selected} := ⟨(c,b),hn⟩
  have hz := retained_candidate e p bin perm old seed z
  rw [paddedField_occupied first q (.inr (.inl z)) (hz.trans (congrArg (fun j => bandCandidate e nSeeds 2 j b) hr))]
  cases col with
  | src => exact h.src c hr
  | dst => exact h.dst c hr
  | width => exact h.span c hr

private theorem active_hook (a : A) (d : Fin D) (c : {c : p.layout.Edge // bin c = some (perm d a)})
    (source : Bool) (hr : old c.val = r)
    (h : Represents e p bin perm positive oldSite old seed dummy (if source then 0 else 1) r (some (d,true)) flag v)
    (first : Fin D × Bool) (q : Counts e p bin perm) (col : Column) :
    activeWord (if source then 0 else 1) (flag .positive) v col =
      paddedField e p bin perm positive oldSite old seed dummy (if source then 0 else 1) r
        (some (d,true)) first q col := by
  let z := seedHook e p bin perm a d c source
  let t := partition p.layout bin perm m
  let u := t.includeEdge a (prefixEdge p.layout bin perm m a d c).val
  have hn : edgeRows e p bin perm old seed z =
      bandCandidate e nSeeds (if source then 0 else 1) r (some (d,true)) := by
    subst r
    cases source
    · exact (hook_candidate e p bin perm old seed u).2
    · exact (hook_candidate e p bin perm old seed u).1
  rw [paddedField_occupied first q z hn]
  obtain ⟨hs,hd,hw⟩ := hook_fields e p bin perm positive first q (fun a => (seed a).val) a d c source
  cases col with
  | width =>
    exact (h.span c.val hr).trans ((descriptor_width p.layout bin perm m (fun a => (seed a).val) c _).trans hw.symm)
  | src =>
    change _ = (siteRows e p oldSite seed ((output e p bin perm positive first q).layout.src z)).val
    rw [hs]
    cases source
    · exact h.dst c.val hr
    · exact h.src c.val hr
  | dst =>
    change _ = (siteRows e p oldSite seed ((output e p bin perm positive first q).layout.dst z)).val
    rw [hd]
    have hp := h.orientation c.val hr
    have hterm := h.terminal c.val hr d rfl (perm d a) c.property
    simp only [Equiv.symm_apply_apply] at hterm
    cases source <;> cases hc : positive c.val <;> rw [hc] at hp
    all_goals rw [hp]
    all_goals first | exact hterm true | exact hterm false

private theorem active_selected (source : Bool) (c : p.layout.Edge) (hr : old c = r)
    (hs : (c,b) ∈ (partition p.layout bin perm m).selected)
    (h : Represents e p bin perm positive oldSite old seed dummy (if source then 0 else 1) r b flag v)
    (first : Fin D × Bool) (q : Counts e p bin perm) (col : Column) :
    activeWord (if source then 0 else 1) (flag .positive) v col =
      paddedField e p bin perm positive oldSite old seed dummy (if source then 0 else 1) r b first q col := by
  obtain ⟨hch,d,rfl⟩ := (selected_iff p bin perm c b).mp hs
  cases ha : bin c with
  | none => simp [ha] at hch
  | some a =>
    let u : {u : p.layout.Edge // bin u = some (perm d ((perm d).symm a))} :=
      ⟨c, by simpa only [Equiv.apply_symm_apply] using ha⟩
    exact active_hook ((perm d).symm a) d u source hr h first q col

/-- The serializer reproduces the occupancy bit and all three numeric fields of every old-band
candidate on every histogram branch, including padding loops and zero-width selected hooks. -/
theorem Represents.correct (h : Represents e p bin perm positive oldSite old seed dummy k r b flag v)
    (first : Fin D × Bool) (q : Counts e p bin perm) :
    (enabled k (isPrefix b) flag = true ↔
      bandCandidate e nSeeds k r b ∈ Set.range (outputRows e p bin perm positive first q old seed)) ∧
    ∀ col, columnValue k (isPrefix b) flag v col =
      paddedField e p bin perm positive oldSite old seed dummy k r b first q col := by
  refine ⟨h.enabled_iff, fun col => ?_⟩
  by_cases active : enabled k (isPrefix b) flag = true
  · rw [columnValue,ite_eq_left active]
    obtain ⟨c,hr,hkind⟩ := (bandCandidate_mem_iff e p bin perm old seed k r b).mp (h.enabled_iff.mp active)
    fin_cases k
    · exact active_selected true c hr (hkind.mpr (by decide)) h first q col
    · exact active_selected false c hr (hkind.mpr (by decide)) h first q col
    · exact active_retained h first q c hr (fun hs => (by decide : ¬(2 : Fin 3).val < 2) (hkind.mp hs)) col
  · rw [columnValue,ite_eq_right active]
    have hn := (bandCandidate_mem_iff e p bin perm old seed k r b).not.mp (h.enabled_iff.not.mp active)
    obtain ⟨hs,hd,hw⟩ := bandCandidate_hole e p bin perm old seed positive first q dummy k r b hn
    cases col with
    | src => exact h.pad.trans (congrArg (fun v => (siteRows e p oldSite seed v).val) hs.symm)
    | dst => exact h.pad.trans (congrArg (fun v => (siteRows e p oldSite seed v).val) hd.symm)
    | width => exact hw.symm

end Shortening.StaticRows.Serializer

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseCompiled

/-! # Compiling a sparse private cell validator

The generated program guesses the private wire bank once. It checks each copy
of each site box, validates the advertised subtotals in binary, and returns
the signed sum of the passing assignments. Temporary one-hot banks contribute
exactly one extension of each passing assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open scoped Classical

/-- Both conditions on the list of advertised gadget counts. -/
def Directory.countGuards (D : Directory) : Stmt := .seq D.rangeGuard D.subtotalGuards

/-- The combined count check rejects unrecognized identifiers and verifies every announced subtotal. -/
theorem Directory.countGuards_checks (D : Directory) (e : List ℕ) :
    Profile.Tests D.countGuards e (fun b =>
      D.occurrences.all (selectedInRange D.reportedCounts.length b) = true ∧
        ∀ id : Fin D.reportedCounts.length, D.occurrences.countP (selected id.val b) = word b D.reportedCounts[id]) := by
  apply Prefix.checks_congr (Prefix.seq_checks (D.rangeGuard_checks e) (D.subtotalGuards_checks e))
  intro b
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, selectedInRange]

/-- Check an assignment to the cell's private and external wires. -/
def Directory.checkAssignment (D : Directory) : Stmt :=
  .seq D.recordGuards (.seq (sweep (factorBody 0) D.blocks 0) D.countGuards)

/-- For an arbitrary physical wire assignment and incoming sign and guard, the
compiled sparse checker evaluates to the exact signed weight of the cell. -/
theorem Directory.value_checkAssignment (D : Directory) (e : List ℕ) (f : Flags) (v : List Bool) :
    value (D.checkAssignment.expand e) f v = TeamTape.haltWeight f.ok f.minus * D.weight (lookup v) := by
  let wires := @decide (∀ r ∈ D.records, r.Valid D.boxes (lookup v)) (Classical.propDecidable _)
  let counts := @decide (D.occurrences.all (selectedInRange D.reportedCounts.length (lookup v)) = true ∧
    ∀ id : Fin D.reportedCounts.length,
      D.occurrences.countP (selected id.val (lookup v)) = word (lookup v) D.reportedCounts[id]) (Classical.propDecidable _)
  let g := D.factorFlags (lookup v) ⟨f.ok && wires, f.minus⟩
  have hdata : Profile.data 0 (lookup v) = lookup v := funext fun i => by simp [Profile.data]
  calc
    value (D.checkAssignment.expand e) f v =
        value ((sweep (factorBody 0) D.blocks 0).expand e ++ D.countGuards.expand e)
          ⟨f.ok && wires, f.minus⟩ v := by
      simpa only [checkAssignment, Stmt.expand, wires] using D.recordGuards_checks e
        ((sweep (factorBody 0) D.blocks 0).expand e ++ D.countGuards.expand e) f v
    _ = value (D.countGuards.expand e) g v := by
      simpa only [hdata, g, factorFlags] using factor_sweep D 0 e (D.countGuards.expand e) ⟨f.ok && wires,f.minus⟩ v
    _ = TeamTape.haltWeight (g.ok && counts) g.minus := by
      simpa only [List.append_nil, value, counts] using D.countGuards_checks e [] g v
    _ = TeamTape.haltWeight f.ok f.minus * D.weight (lookup v) :=
      D.weight_eq_signedGuards (lookup v) f wires counts (by simp [wires]) (by simp [counts])

/-- The sole private-wire guessing block followed by the complete sparse validator. -/
def Directory.program (D : Directory) (privateWires : ℕ) : Stmt :=
  .seq (.loop (.lit privateWires) (.fixed .guess)) D.checkAssignment

/-- Complete signed cell multiplicity, including every private wire exactly once. -/
theorem Directory.value_program (D : Directory) (privateWires : ℕ) (e : List ℕ) (external : List Bool) :
    value ((D.program privateWires).expand e) ⟨true,false⟩ external =
      ∑ x : Fin privateWires → Bool, D.weight (lookup (List.ofFn x ++ external)) := by
  have h : ((D.program privateWires).expand e) =
      List.replicate privateWires .guess ++ D.checkAssignment.expand e := by
    simp [program, Stmt.expand, NatExpr.eval, List.flatMap_def, List.map_const']
  rw [h, value_guessBlock]
  apply Finset.sum_congr rfl
  intro x _
  simp [D.value_checkAssignment, TeamTape.haltWeight]

/-- The finite stack instruction interpreter gives the same signed count when
supplied with the privately expanded stream and its verified execution budget. -/
theorem Directory.execute_program (D : Directory) (privateWires : ℕ) (external : List Bool) (t : ℕ)
    (h : budget ((D.program privateWires).expand []) ≤ t) :
    let ops := (D.program privateWires).expand []
    let start := ((⟨true,false⟩ : Flags), (.fetch : CellMacro.Phase))
    let input := bank (stream ops) external []
    VPVNP.RAMTape.StopsWithin code t start input ∧
      TeamStack.paths code negative t start input =
        ∑ x : Fin privateWires → Bool, D.weight (lookup (List.ofFn x ++ external)) := by
  obtain ⟨hs,hv⟩ := execute ((D.program privateWires).expand []) ⟨true,false⟩ external t h
  exact ⟨hs,hv.trans (D.value_program privateWires [] external)⟩

end CellSparse

end BorderVNP
end Computability
end OAI

end
