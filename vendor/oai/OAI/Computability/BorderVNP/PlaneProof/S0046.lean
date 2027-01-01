module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0036
public import OAI.Computability.BorderVNP.PlaneProof.S0013
public import OAI.Computability.VPVNP.RAMTapeSiteFuel
public import OAI.Computability.VPVNP.RAMTapeInputRoutines
public import OAI.Computability.VPVNP.RAMTapeRoutinePorts
public import OAI.Computability.VPVNP.StructuredStackClock
public import OAI.Computability.BorderVNP.PlaneProof.S0037
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import OAI.Computability.BorderVNP.PlaneProof.S0026
public import Mathlib.Algebra.MvPolynomial.Rename
public import OAI.Computability.BorderVNP.PlaneProof.S0002

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamTapeHandoff

/-!
# Register, program-counter, and tick handoffs between processors

Fix a locally replayed accepting path of the adaptive team RAM. At each block
boundary the next processor receives exactly the state obtained by running the
preceding chunk, together with its cumulative logical time. A halt clears its
instruction fields and is propagated through all remaining processors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP BurstRAM Filter

/-- Register state kept across RAM instructions. Private subroutine tapes and signs
belong to the computation inside a block. -/
structure Control (w k : ℕ) where
  /-- Program counter word. -/
  pc : Word w
  /-- The fixed number of live register words. -/
  regs : Fin k → Word w

variable {w k : ℕ}

/-- Close the live instruction fields as soon as the program accepts. -/
def capture (P : Control w k → TeamRAM.Instr w (Control w k)) (s : Control w k) (tick : Word w) :
    Frame w k :=
  match P s with
  | .accept => .accepted tick
  | _ => .live s.pc s.regs tick

/-- Deterministic register replay on the proposed instruction choices and retrieved old words. -/
def advance (P : Control w k → TeamRAM.Instr w (Control w k)) :
    Control w k → List (TeamRAM.Event w) → Option (Control w k)
  | s, [] => some s
  | s, e :: es => match (P s).advance e.choices e.old with
    | none => none
    | some (next, _) => advance P next es

private theorem advance_prefix (P : Control w k → TeamRAM.Instr w (Control w k))
    (s : Control w k) (front tail : List (TeamRAM.Event w)) (hl : TeamRAM.Local P s (front ++ tail)) :
    ∃ s', advance P s front = some s' ∧ TeamRAM.Local P s' tail := by
  induction front generalizing s with
  | nil => exact ⟨s, rfl, hl⟩
  | cons e es ih =>
    obtain ⟨_, next, hnext, hlocal⟩ := hl
    obtain ⟨s', hs, hl'⟩ := ih next hlocal
    exact ⟨s', by simpa [advance, hnext] using hs, hl'⟩

/-- Charge of a chunk of actual adaptive RAM events. -/
abbrev cost (es : List (TeamRAM.Event w)) : ℕ := RAMBuckets.cost (fun e => e.action.extra) es

/-- Local register replay from an incoming shared frame. A halted frame propagates only
across an empty chunk. A live frame accumulates the entire chunk's charge, checking the
global cap before storing the resulting tick word. -/
def nextFrame (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w) :
    Frame w k → List (TeamRAM.Event w) → Option (Frame w k)
  | .accepted t, es => if es.isEmpty && decide (t ≤ limit) then some (.accepted t) else none
  | .live pc regs t, es =>
    if t.val + cost es ≤ limit.val then (advance P ⟨pc, regs⟩ es).map
      (fun s' => capture P s' (RAMTape.PublicExprMachine.packed w (t.val + cost es))) else none

/-- A legal incoming state is either the native live register state or its canonical
accepted encoding when the native control is already at its terminal. -/
def Incoming (P : Control w k → TeamRAM.Instr w (Control w k)) (s : Control w k) (tick : Word w)
    (f : Frame w k) : Prop :=
  f = .live s.pc s.regs tick ∨ (P s = .accept ∧ f = .accepted tick)

private theorem incoming_capture (P : Control w k → TeamRAM.Instr w (Control w k))
    (s : Control w k) (t : Word w) : Incoming P s t (capture P s t) := by
  cases h : P s <;> simp [Incoming, capture, h]

/-- Validating a chunk recovers the native successor state, its cumulative tick and
a locally valid residual path. In the halted case the residual path must already be empty. -/
theorem nextFrame_spec (P : Control w k → TeamRAM.Instr w (Control w k)) (s : Control w k)
    (t limit : Word w) (f : Frame w k) (hf : Incoming P s t f)
    (front tail : List (TeamRAM.Event w)) (hl : TeamRAM.Local P s (front ++ tail))
    (hc : t.val + cost front ≤ limit.val) :
    ∃ s', TeamRAM.Local P s' tail ∧ nextFrame P limit f front =
      some (capture P s' (RAMTape.PublicExprMachine.packed w (t.val + cost front))) := by
  rcases hf with rfl | ⟨ha, rfl⟩
  · obtain ⟨s', he, hl'⟩ := advance_prefix P s front tail hl
    exact ⟨s', hl', by simp [nextFrame, hc, he]⟩
  · cases front with
    | nil =>
      have htime : t ≤ limit := by simpa [cost, RAMBuckets.cost] using hc
      exact ⟨s, hl, by simp [nextFrame, htime, capture, ha, cost, RAMBuckets.cost]⟩
    | cons e rest =>
      have hx := hl.1
      simp [ha, TeamRAM.Instr.action] at hx

/-- The physical guard's refusal at the next fetched instruction is exactly the local
maximality test for a proposed block, including a call whose read burst would straddle
the boundary. -/
theorem maximalBlock_iff_handoff (H global : ℕ) (front tail : List (TeamRAM.Event w)) :
    Team.MaximalBlock (fun e => e.action.extra) H front tail ↔
      cost front ≤ H ∧ ∀ e rest, tail = e :: rest →
        decision (H-cost front) global e.action.extra = .handoff := by
  change (_ ∧ _) ↔ (_ ∧ _)
  refine ⟨fun ⟨hc, hs⟩ => ⟨hc, fun e rest h => ?_⟩, fun ⟨hc, hs⟩ => ⟨hc, fun e rest h => ?_⟩⟩
  · have he := hs e rest h
    change H < cost front + (1+e.action.extra) at he
    rw [decision_handoff_iff]
    omega
  · have he := (decision_handoff_iff ..).mp (hs e rest h)
    change H < cost front + (1+e.action.extra)
    omega

/-- Inside a scheduled block the next instruction passes both guards at its exact
starting tick. The argument uses the entire burst charge before any private choices. -/
theorem interior_executes (localCap globalCap elapsed : ℕ) (front tail : List (TeamRAM.Event w))
    (e : TeamRAM.Event w) (hl : cost (front ++ e :: tail) ≤ localCap)
    (hg : elapsed + cost (front ++ e :: tail) ≤ globalCap) :
    decision (localCap-cost front) (globalCap-(elapsed+cost front)) e.action.extra = .execute := by
  rw [decision_execute_iff]
  simp only [cost, RAMBuckets.cost_append, RAMBuckets.cost] at hl hg ⊢
  omega

/-- The full list of outgoing processor frames, including the last processor's terminal.
At an internal boundary the compared outgoing raw bits are exactly the successor's inputs. -/
def Chain (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w) :
    Frame w k → List (List (TeamRAM.Event w)) → List (Frame w k) → Prop
  | _, [], fs => fs = []
  | _, _ :: _, [] => False
  | f, block :: blocks, f' :: fs => nextFrame P limit f block = some f' ∧ Chain P limit f' blocks fs

/-- The local boundary tests force every handoff frame, including in singleton teams. -/
theorem chain_unique (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w)
    {f : Frame w k} {blocks : List (List (TeamRAM.Event w))} {fs gs : List (Frame w k)}
    (hf : Chain P limit f blocks fs) (hg : Chain P limit f blocks gs) : fs = gs := by
  induction blocks generalizing f fs gs with
  | nil => exact hf.trans hg.symm
  | cons b bs ih =>
    cases fs with
    | nil => exact hf.elim
    | cons x xs =>
      cases gs with
      | nil => exact hg.elim
      | cons y ys =>
        obtain rfl := Option.some.inj (hf.1.symm.trans hg.1)
        exact congrArg (_ :: ·) (ih hf.2 hg.2)

/-- All processor boundaries can be filled, and the last processor finishes with a
canonical accepted halt at the cumulative charge of the full path. -/
theorem exists_chain (P : Control w k → TeamRAM.Instr w (Control w k)) (s : Control w k)
    (t limit : Word w) (f : Frame w k) (hf : Incoming P s t f)
    (bs : List (List (TeamRAM.Event w))) (hl : TeamRAM.Local P s bs.flatten)
    (hc : t.val + cost bs.flatten ≤ limit.val) :
    ∃ fs : List (Frame w k), Chain P limit f bs fs ∧ fs.length = bs.length ∧
      (bs ≠ [] → fs.getLast? = some (.accepted (RAMTape.PublicExprMachine.packed w (t.val+cost bs.flatten)))) := by
  induction bs generalizing s t f with
  | nil => exact ⟨[], rfl, rfl, fun h => (h rfl).elim⟩
  | cons x xs ih =>
    have hfull : cost (x :: xs).flatten = cost x + cost xs.flatten := RAMBuckets.cost_append _ _ _
    have hx : t.val + cost x ≤ limit.val := by rw [hfull] at hc; omega
    obtain ⟨s', hrest, hnext⟩ := nextFrame_spec P s t limit f hf x xs.flatten hl hx
    let t' := RAMTape.PublicExprMachine.packed w (t.val + cost x)
    let next := capture P s' t'
    have ht' : t'.val = t.val+cost x := RAMTape.PublicExprMachine.packed_val (hx.trans_lt limit.isLt)
    have htail : t'.val+cost xs.flatten ≤ limit.val := by rw [hfull] at hc; omega
    obtain ⟨fs, hv, hlen, hend⟩ := ih s' t' next (incoming_capture ..) hrest htail
    refine ⟨next :: fs, ⟨hnext, hv⟩, by simp [hlen], fun _ => ?_⟩
    rw [hfull, ← Nat.add_assoc, ← ht']
    cases xs with
    | nil =>
      have hf' : fs = [] := hv
      subst fs
      have hstop : P s' = .accept := hrest
      simp [cost, RAMBuckets.cost, next, capture, hstop]
    | cons y ys =>
      have he := hend (by simp)
      simp [List.getLast?_cons, he]

/-- For each positive team size, an accepting adaptive execution under the global clock
has one greedy block partition and one list of handoffs from the prescribed initial PC
and registers to the propagated accepted halt. The only transmitted path-dependent data
are the register state and logical time. -/
theorem eventually_unique_handoffs {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3 / 2)
    :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r → ∀ {w k : ℕ} (P : Control w k → TeamRAM.Instr w (Control w k))
      (start : Control w k) (limit : Word w), limit.val = TeamScales.ticks ξ r n →
      ∀ (es : List (TeamRAM.Event w)), TeamRAM.Local P start es →
      (∀ e ∈ es, e.action.extra ≤ TeamScales.width n (1/2)) → cost es ≤ limit.val →
      ∃! joint : List (List (TeamRAM.Event w)) × List (Frame w k),
        joint.1.length = r ∧ joint.1.flatten = es ∧ Team.ValidBlocks (fun e => e.action.extra)
          (TeamScales.block ξ n) joint.1 ∧
        Chain P limit (initial start.pc start.regs) joint.1 joint.2 ∧ joint.2.length = r ∧
        joint.2.getLast? = some (.accepted (RAMTape.PublicExprMachine.packed w (cost es))) := by
  filter_upwards [TeamScales.eventually_ticks_fit hξ hξ'] with n ht
  intro r hr w k P start limit hlim es hl hburst hcost
  obtain ⟨blocks, ⟨hrb, hflat, hv⟩, hu⟩ := Team.existsUnique_teamBlocks _ (TeamScales.block ξ n)
    (TeamScales.width n (1/2)) r es hburst (hcost.trans (hlim ▸ (ht r hr).le))
  have hpath : TeamRAM.Local P start blocks.flatten := hflat ▸ hl
  have hcap : (0 : Word w).val + cost blocks.flatten ≤ limit.val := by simpa [hflat] using hcost
  obtain ⟨frames, hchain, hlen, hlast⟩ := exists_chain P start 0 limit _ (Or.inl rfl) blocks hpath hcap
  have hne : blocks ≠ [] := by rintro rfl; simp at hrb; omega
  have hend := hlast hne
  refine ⟨(blocks,frames), ⟨hrb, hflat, hv, hchain, hlen.trans hrb, by simpa [hflat] using hend⟩, ?_⟩
  rintro ⟨bs, fs⟩ ⟨hb', hf', hv', hc', _, _⟩
  obtain rfl := hu bs ⟨hb', hf', hv'⟩
  exact congrArg (Prod.mk bs) (chain_unique P limit hc' hchain)

/-- The rounded binary logarithm of `2nr` suffices for the actual cumulative tick bound. -/
theorem ticks_fit_word {ξ : ℝ} (hξ : 0 ≤ ξ) {n r : ℕ} (hn : 1 ≤ n) (hr : 0 < r) :
    TeamScales.ticks ξ r n < 2 ^ TeamScales.logWidth r n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have htime : (n : ℝ) ^ (1 - ξ / 2) ≤ n := by
    calc
      _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
      _ = _ := Real.rpow_one _
  have hcap : TeamScales.ticks ξ r n ≤ r*n := by
    have h := (Nat.floor_le (mul_nonneg (by positivity : 0 ≤ (r : ℝ))
      (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (1 - ξ / 2)))).trans
      (mul_le_mul_of_nonneg_left htime (by positivity : 0 ≤ (r : ℝ)))
    exact_mod_cast h
  have hw : TeamScales.logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold TeamScales.logWidth
    rw [← Real.natCeil_logb_natCast]; push_cast; rfl
  rw [hw]
  apply hcap.trans_lt (lt_of_lt_of_le _ (Nat.le_pow_clog (by decide) (2*n*r)))
  have hnpos : 0 < n*r := Nat.mul_pos (by omega) hr
  rw [Nat.mul_comm r n, Nat.mul_assoc]
  omega

/-- The `r-1` physical link strings are the encodings of all but the final outgoing frame. -/
def sharedBits (fs : List (Frame w k)) : List (List Bool) := fs.dropLast.map Frame.bits

/-- Every actual typed processor trace determines the correct number of successor links. -/
theorem sharedBits_length (fs : List (Frame w k)) : (sharedBits fs).length = fs.length-1 := by
  simp [sharedBits]

/-- A complete processor assignment, including the register handoffs and the sorted
memory checks and predecessor records within the team. -/
structure Joint (w k r h : ℕ) where
  /-- Per-processor instruction blocks, records, and cross-block sorting checks. -/
  history : TeamTranscript.History (TeamRAM.Event w) (Word w) r h
  /-- The successive outgoing register frames, with a final local verdict. -/
  frames : List (Frame w k)

/-- The accepted local data agree with all globally shared fields, preserving the native
program counter, registers, clock and per-instruction sign contributions. -/
def Joint.Valid {r h : ℕ} (t : Joint w k r h) (hr : 0 < r) (H : ℕ)
    (P : Control w k → TeamRAM.Instr w (Control w k)) (start : Control w k)
    (limit : Word w) (I : ℕ) (header : ℕ → Word w) (es : List (TeamRAM.Event w))
    (bits : List (List Bool)) (place : Equiv.Perm (Fin (2 ^ (h+Nat.clog 2 r)))) : Prop :=
  t.history.Valid hr H TeamRAM.Event.action I header place es ∧ TeamRAM.Local P start es ∧
    TeamRAM.Claims 1 es (t.history.records.drop I) ∧ es.map TeamRAM.Event.choices = bits ∧
    Chain P limit (initial start.pc start.regs) t.history.chunks t.frames ∧ t.frames.length = r ∧
    t.frames.getLast? = some (.accepted (RAMTape.PublicExprMachine.packed w (cost es))) ∧
    t.history.weight (TeamRAM.Sign.value ∘ TeamRAM.Event.sign) =
      (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod

/-- At the exact team clock, a genuine accepting adaptive RAM path has a unique joint
assignment of scheduled events, checked memory, physical Batcher data, and successor
register frames. Conversely a passing joint assignment recovers the native accepting path.
The choice of a sufficiently wide word, the global cap and the initial state precede all
path data. -/
theorem eventually_execute_iff_joint {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, ∀ hr : 0 < r, ∀ {w k : ℕ}
      (P : Control w k → TeamRAM.Instr w (Control w k)) (start : Control w k) (limit : Word w),
      limit.val = TeamScales.ticks ξ r n → ∀ I : ℕ, I ≤ r*(3*TeamScales.block ξ n) →
      ∀ (header : ℕ → Word w) (es : List (TeamRAM.Event w)) (bits : List (List Bool)),
      (∀ e ∈ es, e.action.extra ≤ TeamScales.width n (1/2)) → cost es ≤ limit.val →
      let h := Nat.clog 2 (4 * TeamScales.block ξ n)
      ∀ place : Equiv.Perm (Fin (2 ^ (h+Nat.clog 2 r))),
        TeamRAM.execute P start (RAMMemory.initialMemory I header) bits = some es ↔
        ∃! t : Joint w k r h, t.Valid hr (TeamScales.block ξ n) P start limit I header es bits place := by
  filter_upwards [TeamScales.eventually_ticks_fit hξ hξ', eventually_unique_handoffs hξ hξ'] with n ht hj
  intro r hr w k P start limit he I hi header es bits hburst hcost h place
  have hc := hcost.trans (he ▸ (ht r hr).le)
  have fit := TeamTranscript.accesses_length_le TeamRAM.Event.action header es hi
    (hc.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..)))
  obtain ⟨hist, hv, uh⟩ := TeamTranscript.existsUnique_history hr h _ _ TeamRAM.Event.action I header
    place es hburst hc fit
  constructor
  · intro actual
    obtain ⟨hl, hm, hb⟩ := TeamRAM.execute_spec actual
    obtain ⟨⟨bs, fs⟩, ⟨hlen, hf, hs, chain, hfs, hend⟩, _⟩ := hj r hr P start limit he es hl hburst hcost
    have hchunks : hist.chunks = bs := by
      have h₁ := hv.2.2.1.eq_teamBlocks
      have h₂ := hs.eq_teamBlocks
      rw [hv.1, hv.2.1] at h₁
      rw [hlen, hf] at h₂
      exact h₁.symm.trans h₂
    rw [← hchunks] at chain
    refine ⟨⟨hist,fs⟩, ⟨hv, hl, (TeamRAM.claims_of_history_iff hv fit).mpr hm, hb,
      chain, hfs, hend, hv.weight_eq _⟩, ?_⟩
    rintro ⟨hist',fs'⟩ ⟨hv', _, _, _, hc', _, _, _⟩
    obtain rfl := uh hist' hv'
    obtain rfl := chain_unique P limit hc' chain
    rfl
  · rintro ⟨t, ⟨hv', hl, old, hb, _, _, _, _⟩, _⟩
    exact TeamRAM.execute_iff.mpr ⟨hl, (TeamRAM.claims_of_history_iff hv' fit).mp old, hb⟩

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamClockedProgram

/-! # The signed local processor clock on every physical input

The program measures the length of its own literal input, builds a unary clock, and then
executes the signed stack validator. It rejects if the clock expires. Even malformed inputs
cannot evade this clock. The input length and the fuel are computed inside the machine.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamClocked

open VPVNP.RAMTape VPVNP.UniversalMachine StackCompiler Filter

/-- Separate original validator stacks, unary arithmetic stacks, and input-reader scratch. -/
inductive Port (K : Type) where
  | user (p : K)
  | tally (p : SiteFuel.Port)
  | reader (p : InputPort)
  deriving DecidableEq, Fintype

variable {K Q : Type} [DecidableEq K]

private def readerPort (input : K) : InputPort → Port K
  | .input => .user input
  | .size => .tally .length
  | p => .reader p

omit [DecidableEq K] in
private theorem reader_inj (input : K) : Function.Injective (readerPort input) := by
  rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp [readerPort]

private def guardPort : (K ⊕ Unit) → Port K
  | .inl p => .user p
  | .inr _ => .tally .fuel

omit [DecidableEq K] in
private theorem guard_inj : Function.Injective (guardPort (K := K)) := by
  rintro (p | ⟨⟩) (r | ⟨⟩) <;> simp [guardPort]

/-- Fixed length measurement and unary power routine preceding the validator. -/
def startup (input : K) (u : ℕ) : FiniteRoutine (Port K) :=
  ((FiniteRoutine.ofRoutine InputReader.lengthRoutine).onPorts (readerPort input)).followedBy
    ((FiniteRoutine.ofRoutine (SiteFuel.program u).code).onPorts Port.tally)

/-- Exact number of stack instructions used to construct the clock from the input. -/
def prepSteps (u n : ℕ) : ℕ := 5*n + 2 + (SiteFuel.program u).work (SiteFuel.initial n 0 0)

private def prepared (input : K) (u : ℕ) (raw : Word) : Stacks (Port K) :=
  Function.update (Function.update (labeledInput (Port.user input) raw) (.tally .length)
    (List.replicate raw.length true)) (.tally .fuel) (List.replicate (raw.length^u) true)

private theorem startup_runs (input : K) (u : ℕ) (raw : Word) :
    (startup input u).Runs (prepSteps u raw.length) (labeledInput (Port.user input) raw) (prepared input u raw) := by
  let s := labeledInput (Port.user input) raw
  let mid := Function.update s (.tally .length) (List.replicate raw.length true)
  let small := labeledInput InputPort.input raw
  have pre := InputReader.lengthRoutine_runs small (by simp [small, labeledInput])
  have hpre : ((FiniteRoutine.ofRoutine InputReader.lengthRoutine).onPorts (readerPort input)).Runs
      (5*raw.length+2) s mid := by
    apply FiniteRoutine.runs_onPorts_framed _ (reader_inj input) (h := pre)
    · intro k; cases k <;> simp [readerPort, s, small, labeledInput]
    · intro k; cases k <;> simp [readerPort, mid, s, small, labeledInput]
    · intro p hp
      exact Function.update_of_ne (Ne.symm (hp .size)) ..
  have pow := SiteFuel.runs raw.length 0 0 u
  have hpow : ((FiniteRoutine.ofRoutine (SiteFuel.program u).code).onPorts Port.tally).Runs
      ((SiteFuel.program u).work (SiteFuel.initial raw.length 0 0)) mid (prepared input u raw) := by
    apply FiniteRoutine.runs_onPorts_framed _ (fun _ _ => Port.tally.inj) (h := pow)
    · intro k; cases k <;> simp [mid, s, labeledInput, Tally.encode, SiteFuel.initial]
    · intro k; cases k <;> simp [prepared, labeledInput, Tally.encode, SiteFuel.initial, SiteFuel.result, SiteFuel.powered]
    · intro p hp
      exact Function.update_of_ne (Ne.symm (hp .fuel)) ..
  exact hpre.followedBy hpow

/-- The measured-clock control starts in its deterministic prefix and then follows the
original branching validator, consuming one guard bit per original instruction. -/
def code (input : K) (u : ℕ) (src : StackCode K Q) (start : Q) :
    StackCode (Port K) ((startup input u).State ⊕ TeamGuard.Phase Q)
  | .inl q => ((startup input u).body.code q).rename id
      (Option.elim · (.inr (.check start)) Sum.inl)
  | .inr q => (TeamGuard.code src q).rename guardPort Sum.inr

/-- The sign is read only at the validator's own accepting instruction. -/
def negative (input : K) (u : ℕ) (neg : Q → Bool) : (startup input u).State ⊕ TeamGuard.Phase Q → Bool :=
  Sum.elim (fun _ => false) (TeamGuard.negative neg)

private theorem startup_linked (input : K) (u : ℕ) (src : StackCode K Q) (start : Q) (raw : Word) :
    StackRuns (code input u src start) (prepSteps u raw.length) (.inl (startup input u).body.entry)
      (labeledInput (Port.user input) raw) (.inr (.check start)) (prepared input u raw) := by
  let label (z : Option (startup input u).State) : (startup input u).State ⊕ TeamGuard.Phase Q := z.elim (.inr (.check start)) Sum.inl
  have row (q) (hc : ((startup input u).body.standalone q).returns = false) :
      code input u src start (label q) = ((startup input u).body.standalone q).rename id label := by
    cases q with
    | none => contradiction
    | some q => rfl
  let base := labeledInput (Port.user input) raw
  have eqs (s : Stacks (Port K)) : installStacks id base s = s := by
    funext i; exact installStacks_at Function.injective_id base s i
  simpa only [eqs, label, Option.elim_some, Option.elim_none] using (startup_runs input u raw).lift id Function.injective_id label base row

/-- The fixed input-measuring machine halts on every string. Its path value is the original
validator's signed count at exactly `raw.length^u` steps, even when the latter times out. -/
theorem stack_run (input : K) (u : ℕ) (src : StackCode K Q) (neg : Q → Bool) (start : Q) (raw : Word) :
    let T := 2 * raw.length^u + 2 + prepSteps u raw.length
    let P := code input u src start
    let q := Sum.inl (startup input u).body.entry
    let s := labeledInput (Port.user input) raw
    StopsWithin P T q s ∧ TeamStack.paths P (negative input u neg) T q s =
      TeamStack.paths src neg (raw.length^u) start (labeledInput input raw) := by
  intro T P q s
  let sz := raw.length^u
  let data := labeledInput input raw
  let base := prepared input u raw
  have hbase : installStacks guardPort base (TeamGuard.bank data sz) = base := by
    apply installStacks_eq guard_inj
    rintro (p | ⟨⟩) <;> simp [base, data, sz, prepared, guardPort, TeamGuard.bank, labeledInput]
  have ⟨hs, hv⟩ := TeamGuard.executes src neg start data sz
  have hst := (stopsWithin_lift (target := P) guardPort guard_inj Sum.inr base (fun _ => rfl)
    (2*sz+2) (.check start) (TeamGuard.bank data sz)).mpr hs
  have hval := TeamGuard.paths_lift (target := P) (neg := TeamGuard.negative neg) (neg' := negative input u neg)
    guardPort guard_inj Sum.inr base (fun _ => rfl) (fun _ => rfl) (2*sz+2) (.check start) (TeamGuard.bank data sz)
  rw [hbase] at hst hval
  have prep := startup_linked input u src start raw
  exact ⟨(prep.stopsWithin_iff (2*sz+2)).mpr hst,
    (TeamGuard.runs_paths prep (negative input u neg) (2*sz+2)).trans (hval.trans hv)⟩

/-- The complete startup, timeout checks, and quadratic two-tape compilation fit the
actual `n^100` coefficient clock. The length threshold may depend on the fixed stack bank. -/
theorem eventually_tape_clock (ports u : ℕ) (hu : 1 ≤ u) (hexp : 2*(u+2)+1 ≤ 100) :
    ∀ᶠ n : ℕ in atTop, let T := 2*n^u + 2 + prepSteps u n
      T * (6*(n+ports+T)+4) ≤ n^100 := by
  let c := (26*u+113)*2^(u+1)
  filter_upwards [eventually_ge_atTop (max 28 (max ports (c+11)))] with n hn
  have hn28 := (le_max_left ..).trans hn
  have hports := (le_max_left ..).trans ((le_max_right ..).trans hn)
  have hc := (le_max_right ..).trans ((le_max_right ..).trans hn)
  have hn1 : 1 ≤ n := by omega
  let B := n^(u+1)
  have hBn : n ≤ B := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have hBu : n^u ≤ B := Nat.pow_le_pow_right hn1 (Nat.le_succ u)
  have hp := SiteFuel.work_le n 0 0 u hu (Nat.zero_le _) (Nat.zero_le _)
  have hm : (n+1)^(u+1) ≤ (2*n)^(u+1) := Nat.pow_le_pow_left (by omega) _
  rw [mul_pow] at hm
  have hh := hp.trans (Nat.mul_le_mul_left (26*u+113) hm)
  rw [← Nat.mul_assoc] at hh
  change _ ≤ c*B at hh
  let T := 2*n^u+2+prepSteps u n
  have hT : T ≤ n^(u+2) := calc
    _ ≤ (c+11)*B := by dsimp only [T, prepSteps]; rw [Nat.add_mul]; omega
    _ ≤ n*B := Nat.mul_le_mul_right _ hc
    _ = _ := (Nat.pow_succ' ..).symm
  have hBig : n ≤ n^(u+2) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  change T * (6*(n+ports+T)+4) ≤ _
  calc
    _ ≤ n^(u+2)*(28*n^(u+2)) := Nat.mul_le_mul hT (by omega)
    _ = 28*n^(2*(u+2)) := by rw [Nat.mul_comm 2 (u+2), pow_mul]; ring
    _ ≤ n*n^(2*(u+2)) := Nat.mul_le_mul_right _ hn28
    _ = n^(2*(u+2)+1) := (Nat.pow_succ' ..).symm
    _ ≤ n^100 := Nat.pow_le_pow_right hn1 hexp

variable [Fintype K] [Fintype Q]

/-- Literal signed universal program that measures its own input and clocks the validator. -/
noncomputable def machine (input : K) (u : ℕ) (src : StackCode K Q) (neg : Q → Bool) (start : Q) : Program :=
  TeamStack.machine (labeledCode (Port.user input) (code input u src start)) (negative input u neg)
    (.inl (startup input u).body.entry)

/-- Every sufficiently long input carrying this single program, including malformed
validator payloads, returns exactly the `n^u`-step signed source computation. -/
theorem eventually_prefix_value (input : K) (u : ℕ) (hu : 1 ≤ u) (hexp : 2*(u+2)+1 ≤ 100)
    (src : StackCode K Q) (neg : Q → Bool) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ payload : Word,
      let raw := programPrefix (machine input u src neg start) ++ payload
      raw.length = n → signedCount raw.get = TeamStack.paths src neg (n^u) start (labeledInput input raw) := by
  filter_upwards [eventually_tape_clock (Fintype.card (Port K)+1) u hu hexp] with n clock
  intro payload raw hlen
  let T := 2*raw.length^u+2+prepSteps u raw.length
  have ⟨hs, hv⟩ := stack_run input u src neg start raw
  have h := TeamGuard.prefix_named (Port.user input) (code input u src start) (negative input u neg)
    (.inl (startup input u).body.entry) payload T hs
  change T * (6 * (raw.length + (Fintype.card (Port K)+1) + T) + 4) ≤ raw.length^100 → _ at h
  exact (h (by simpa only [T, hlen] using clock)).trans (by rw [← hlen]; exact hv)

end TeamClocked

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDirectoryKeys

/-! # Row-major candidate indices in the populated delivery table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- Arithmetic index of one private bundle/site and one of its two tail pieces. -/
def privateIndex (j k : ℕ) := 2*j+k

/-- Arithmetic index of a live delivery piece in team, processor, field and site order. -/
def Layout.liveIndex (d : Layout) (t p f k : ℕ) :=
  2*d.entries + (d.literal/d.block+2)*(d.fields*(d.processors*t+p)+f)+k

private theorem pair_index_lt {n m i j : ℕ} (hi : i < n) (hj : j < m) : m*i+j < n*m := by
  have h := Nat.mul_le_mul_left m (show i+1 ≤ n from hi)
  rw [Nat.mul_succ] at h
  rw [Nat.mul_comm n m]
  omega

/-- Every private pair of indices decodes to its actual candidate, in its prefix of
the table. -/
theorem Layout.row_privateIndex (d : Layout) (pp lp : ℕ → ℕ × ℕ) (j : Fin d.entries) (k : Fin 2) :
    privateIndex j k < d.candidates ∧ d.row pp lp (privateIndex j k) = d.privateRow pp j k := by
  have h := pair_index_lt j.isLt k.isLt
  rw [Nat.mul_comm d.entries 2] at h
  refine ⟨h.trans_le (Nat.le_add_right ..),?_⟩
  simp only [Layout.row,privateIndex,h,ite_true,Nat.mul_add_div (by decide : 0 < 2),
    Nat.div_eq_of_lt k.isLt,Nat.add_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt k.isLt]

/-- Every legal team, processor, field and intersected-site step decodes to that same
live-field candidate in the public directory. -/
theorem Layout.row_liveIndex (d : Layout) (pp lp : ℕ → ℕ × ℕ) (t : Fin d.teams) (p : Fin d.processors)
    (f : Fin d.fields) (k : Fin (d.literal/d.block+2)) :
    d.liveIndex t p f k < d.candidates ∧ d.row pp lp (d.liveIndex t p f k) = d.liveRow lp t p f k := by
  have h₁ := pair_index_lt t.isLt p.isLt
  have h₂ := pair_index_lt h₁ f.isLt
  have h₃ := pair_index_lt h₂ k.isLt
  refine ⟨?_,?_⟩
  · unfold liveIndex candidates
    omega
  · have hn : ¬ d.liveIndex t p f k < 2*d.entries := by unfold liveIndex; omega
    rw [Layout.row,ite_eq_right hn]
    simp only [liveIndex,Nat.add_assoc,Nat.add_sub_cancel_left,
      Nat.mul_add_div (Nat.zero_lt_of_lt k.isLt),Nat.mul_add_div (Nat.zero_lt_of_lt f.isLt),
      Nat.mul_add_div (Nat.zero_lt_of_lt p.isLt),Nat.div_eq_of_lt k.isLt,Nat.div_eq_of_lt f.isLt,
      Nat.div_eq_of_lt p.isLt,Nat.add_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt k.isLt,
      Nat.mod_eq_of_lt f.isLt,Nat.mod_eq_of_lt p.isLt]

/-- The compact table contains precisely the nonempty rows at publicly enumerated
candidate positions. -/
theorem Layout.mem_directory_iff (d : Layout) (pp lp : ℕ → ℕ × ℕ) (r : Row) :
    r ∈ d.directory pp lp ↔ ∃ i < d.candidates, d.row pp lp i = r ∧ 0 < r.width := by
  simp only [directory,List.mem_filter,List.mem_map,List.mem_range,decide_eq_true_eq]
  aesop

/-- Every private bit in the concatenation has a populated record carrying it from its
actual reserved processor tail to its receiving slot. -/
theorem Layout.private_delivered (d : Layout) (pp lp : ℕ → ℕ × ℕ) (j : Fin d.entries)
    (ht : 0 < d.literal/2) (hs : d.description ≤ d.literal/2) (bit : Fin d.description) :
    ∃ r ∈ d.directory pp lp, ∃ e < r.width,
      r.cell = (pp j).1 ∧ r.slot+e = (pp j).2+bit ∧
      (r.team*d.processors+r.processor)*(d.literal/2)+(r.offset+e-(d.literal-d.literal/2)) =
        j.val*d.description+bit := by
  obtain ⟨k,⟨e,he,hc,hd,hsrc⟩,_⟩ := d.private_bit pp j ht hs bit
  obtain ⟨hindex,hrow⟩ := d.row_privateIndex pp lp j k
  exact ⟨_,(d.mem_directory_iff ..).mpr ⟨_,hindex,hrow,Nat.zero_lt_of_lt he⟩,e,he,hc,hd,hsrc⟩

/-- Every processor pin, including the extra substituted pin field, reaches its original
site-block slot through an actually populated interval. -/
theorem Layout.live_delivered (d : Layout) (pp lp : ℕ → ℕ × ℕ) (t : Fin d.teams) (p : Fin d.processors)
    (f : Fin d.fields) (hb : 0 < d.block) (bit : Fin d.literal) :
    let pos := p.val*d.stride+f.val*(d.literal+(d.teams-1)*d.link)+bit
    let dest := lp (t.val*d.sites+pos/d.block)
    ∃ r ∈ d.directory pp lp, ∃ e < r.width, r.team = t.val ∧ r.processor = p.val ∧
      r.field = f.val ∧ r.offset+e = bit.val ∧ r.cell = dest.1 ∧ r.slot+e = dest.2+pos%d.block := by
  obtain ⟨k,⟨e,he,ho,hc,hd⟩,_⟩ := d.live_bit lp t p f hb bit
  obtain ⟨hindex,hrow⟩ := d.row_liveIndex pp lp t p f k
  exact ⟨_,(d.mem_directory_iff ..).mpr ⟨_,hindex,hrow,Nat.zero_lt_of_lt he⟩,e,he,rfl,rfl,rfl,ho,hc,hd⟩

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResiduePackedGuess

/-!
# Power-basis limb encoding of the guessed interpolation points

A processor may guess one fixed-width binary word for each prime-field coordinate of
each grid point. It rejects out-of-range limbs and the all-zero field element. Thus
each tuple of units occurs exactly once in the sum, including when the prime is odd
and the word capacity strictly exceeds the characteristic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open Module ResidueBox
open scoped BigOperators Classical

variable {p d w : ℕ} [Fact p.Prime] {K E ι σ : Type*} [Field K] [Algebra (ZMod p) K]

/-- A fixed-width word per basis coordinate of a grid field element. -/
abbrev LimbWords (d w : ℕ) := Fin d → Fin (2 ^ w)

/-- Decode the prime-field coordinates of a guessed element in the supplied basis. -/
noncomputable def unpackScalar (B : Basis (Fin d) (ZMod p) K) (a : LimbWords d w) : K :=
  B.equivFun.symm fun j => ((a j).val : ZMod p)

/-- A valid nonzero field word has all limbs in range and at least one nonzero limb. -/
def validLimbs (p : ℕ) (a : LimbWords d w) : Prop :=
  (∀ j, (a j).val < p) ∧ ∃ j, (a j).val ≠ 0

private noncomputable def packScalar (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w)
    (a : K) : LimbWords d w :=
  fun j => ⟨(B.equivFun a j).val, (ZMod.val_lt _).trans_le hw⟩

private theorem unpack_pack (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w) (a : K) :
    unpackScalar B (packScalar B hw a) = a := by
  apply B.equivFun.injective
  simp [unpackScalar, packScalar]

private theorem pack_unpack (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w)
    (a : LimbWords d w) (h : ∀ j, (a j).val < p) :
    packScalar B hw (unpackScalar B a) = a := by
  funext j
  apply Fin.ext
  simp only [packScalar, unpackScalar, LinearEquiv.apply_symm_apply]
  exact ZMod.val_natCast_of_lt (h j)

private theorem valid_pack (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w) (a : Kˣ) :
    validLimbs p (packScalar B hw a.val) := by
  refine ⟨fun j => ZMod.val_lt _, ?_⟩
  by_contra! h
  apply a.ne_zero
  apply B.equivFun.injective
  funext j
  have := h j
  change (B.equivFun a.val j).val = 0 at this
  simpa using ((ZMod.val_eq_zero _).mp this)

private theorem unpack_ne_zero (B : Basis (Fin d) (ZMod p) K) (a : LimbWords d w)
    (h : validLimbs p a) : unpackScalar B a ≠ 0 := by
  obtain ⟨j, hj⟩ := h.2
  intro hzero
  apply hj
  have e := congrFun (congrArg B.equivFun hzero) j
  simp only [unpackScalar, LinearEquiv.apply_symm_apply, map_zero, Pi.zero_apply] at e
  simpa [ZMod.val_natCast_of_lt (h.1 j)] using congrArg ZMod.val e

/-- Evaluate a grid-tuple function on packed words, returning zero on rejected encodings. -/
noncomputable def packedValue [Fintype ι] {R : Type*} [Zero R] (B : Basis (Fin d) (ZMod p) K)
    (f : (ι → Kˣ) → R) (a : ι → LimbWords d w) : R :=
  if h : ∀ i, validLimbs p (a i) then f (fun i => Units.mk0 _ (unpack_ne_zero B _ (h i))) else 0

/-- Summing over all packed word guesses is equivalent to summing over the multiplicative
grid. No bound or table indexed by the number of grid elements is involved. -/
theorem sum_packedValue [Fintype ι] [Fintype K] {R : Type*} [AddCommMonoid R]
    (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w) (f : (ι → Kˣ) → R) :
    ∑ a : ι → LimbWords d w, packedValue B f a = ∑ x : ι → Kˣ, f x := by
  let c : (ι → Kˣ) ↪ (ι → LimbWords d w) :=
    ⟨fun x i => packScalar B hw (x i), fun x y h => funext fun i => Units.ext <| by
      simpa only [unpack_pack] using congrArg (unpackScalar B) (congrFun h i)⟩
  have henc (x : ι → Kˣ) : packedValue B f (c x) = f x := by
    have h (i : ι) : validLimbs p (c x i) := valid_pack B hw (x i)
    rw [packedValue, dite_eq_left h]
    congr 1
    funext i
    apply Units.ext
    exact unpack_pack B hw (x i)
  calc
    _ = ∑ a ∈ Finset.univ.map c, packedValue B f a := by
      apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro a _ ha
      have hn : ¬∀ i, validLimbs p (a i) := by
        intro h
        apply ha
        refine Finset.mem_map.mpr ⟨fun i => Units.mk0 _ (unpack_ne_zero B _ (h i)), Finset.mem_univ _, ?_⟩
        funext i
        exact pack_unpack B hw (a i) (h i).1
      simp [packedValue, hn]
    _ = _ := by simp only [Finset.sum_map, henc]

/-- A concrete prime-field coordinate of a residue row is the count of successful
power-basis limb guesses and final threshold guesses. -/
theorem packed_entry_count [Fintype σ] [Fintype ι] [Field E] [Algebra (ZMod p) E] [Fintype K]
    (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w) (φ : E →ₐ[ZMod p] K)
    (π : E →ₗ[ZMod p] ZMod p) (π' : K →ₗ[ZMod p] ZMod p) (hπ : π'.comp φ.toLinearMap = π)
    (q : ℕ) (hq : 0 < q) (g : ι → MvPolynomial (Option σ) E)
    (a b : E) (e μ k : Exponent σ) (hwidth : (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ) :
    π ((rowPolynomial q hq g (RingHom.id E) a b e μ).coeff k) =
      ∑ u : Option σ → LimbWords d w, ∑ y : Fin (2 ^ Nat.clog 2 p),
        if y.val < (packedValue B (fun x => π' (pathSummand φ q g a b e μ k x)) u).val then 1 else 0 := by
  simp_rw [count_prime_weight]
  have hm := entry_eq_pathSum φ.toRingHom q hq g a b e μ k hwidth
  rw [← hπ, LinearMap.comp_apply]
  change π' (φ.toRingHom _) = _
  rw [hm, map_sum]
  convert! (sum_packedValue B hw (fun x => π' (pathSummand φ q g a b e μ k x))).symm using 1 <;>
    apply Finset.sum_congr (Finset.ext fun _ => by simp) <;> intros <;> rfl

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueEntryCircuit

/-! # One field circuit for the variable residue-matrix entry

On a valid query, subtracting the test exponent from the extraction index
gives a nonnegative integer in each coordinate. The circuit takes the bits
of those differences, the validity flag, the two field scalars and the
guessed multiplicative-grid tuple as inputs. Neither its wiring nor its
constants depend on the pin indices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open VPVNP Homogenize ResidueBox MvPolynomial
open scoped BigOperators Classical

/-- The three scalar inputs at the end are the validity bit, the monomial
coefficient, and the row basis element, respectively. -/
abbrev EntryInput (σ : Type*) (w : ℕ) := Option σ ⊕ (Option σ × Fin w) ⊕ Fin 3

/-- Field assignment to the variable entry circuit, with zero/one encoding of bits. -/
def entryAssignment {σ K : Type*} [Field K] {w : ℕ} (x : Option σ → Kˣ)
    (bits : Option σ → Fin w → Bool) (valid : Bool) (a b : K) : EntryInput σ w → K :=
  Sum.elim (fun i => (x i : K)) (Sum.elim (fun z => if bits z.1 z.2 then 1 else 0)
    ![if valid then 1 else 0, a, b])

variable {σ ι E K : Type*} [Field E] [Field K] [Fintype K] [Fintype ι] [Fintype σ]

/-- The ordinary polynomial evaluated on guessed field tuples and binary query data.
Inverse powers on the grid use the Fermat exponent `card Kˣ - 1`. -/
noncomputable def entryPolynomial (φ : E →+* K) (q w : ℕ)
    (g : ι → MvPolynomial (Option σ) E) : MvPolynomial (EntryInput σ w) K :=
  C (((Fintype.card Kˣ : K)^Fintype.card (Option σ))⁻¹) *
    X (.inr (.inr 0)) * X (.inr (.inr 1)) * X (.inr (.inr 2)) *
    (∏ t, (rename Sum.inl (map φ (g t))) ^ (q-1)) *
    ∏ i, binaryPower (X (.inl i) ^ (Fintype.card Kˣ-1)) w (fun j => X (.inr (.inl (i,j))))

private theorem unit_inverse_power (x : Kˣ) : (x : K) ^ (Fintype.card Kˣ - 1) = (x : K)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, Nat.sub_add_cancel (Fintype.card_pos (α := Kˣ))]
  exact congrArg Units.val (pow_card_eq_one (x := x))

/-- One fixed polynomial gives the actual summand for every row, column, weight,
and grid tuple. Only valid query words need to encode the difference exponent. -/
theorem eval_entryPolynomial (φ : E →+* K) (q w : ℕ) (g : ι → MvPolynomial (Option σ) E)
    (a b : E) (e μ k : Exponent σ) (x : Option σ → Kˣ) (bits : Option σ → Fin w → Bool)
    (valid : Bool) (hv : valid = true ↔
      inShiftedBox e (sourceIndex q (k-μ)) ((q-1) * ∑ t, (g t).totalDegree))
    (hbits : valid = true → ∀ i j, bits i j = ((sourceIndex q (k-μ) i - e i).toNat).testBit j.val)
    (hwidth : (q-1) * ∑ t, (g t).totalDegree < 2^w) :
    eval (entryAssignment x bits valid (φ a) (φ b)) (entryPolynomial φ q w g) =
      pathSummand φ q g a b e μ k x := by
  let j := sourceIndex q (k-μ)
  let z := entryAssignment x bits valid (φ a) (φ b)
  have hx : z ∘ Sum.inl = fun i => (x i : K) := rfl
  have bit_eval (i : Option σ) : (eval z ∘ (fun r : Fin w => X (Sum.inr (Sum.inl (i,r))))) =
      fun r => if bits i r then 1 else 0 := by
    funext r
    rw [Function.comp_apply, eval_X]
    rfl
  change eval z _ = _
  simp only [entryPolynomial, map_mul, map_prod, map_pow, eval_C, eval_X, eval_rename,
    ← eval₂_eq_eval_map, map_binaryPower, bit_eval]
  change _ * (if valid then 1 else 0) * φ a * φ b *
    (∏ t, eval₂ φ (z ∘ Sum.inl) (g t) ^ (q-1)) *
    (∏ i, binaryPower ((x i : K)^(Fintype.card Kˣ-1)) w (fun r => if bits i r then 1 else 0)) = _
  rw [hx]
  by_cases h : valid = true
  · have he := hv.mp h
    have hpow (i : Option σ) :
        binaryPower ((x i : K)^(Fintype.card Kˣ-1)) w (fun r => if bits i r then 1 else 0) =
        (x i : K) ^ ((e - j) i) := by
      let d := (j i - e i).toNat
      have hd : (d : ℤ) = j i - e i := Int.toNat_of_nonneg (sub_nonneg.mpr (he i).1)
      have hbound : d < 2^w := by
        have hh := (he i).2
        change j i ≤ _ at hh
        omega
      rw [unit_inverse_power, show (fun r : Fin w => if bits i r then (1 : K) else 0) =
        fun r => if d.testBit r.val then 1 else 0 from by simp only [d, j, hbits h],
        binaryPower_testBit _ _ d hbound, inv_pow, ← zpow_natCast, hd, ← zpow_neg]
      congr 1
      change -(j i - e i) = e i - j i
      omega
    simp only [hpow, h, ite_true, mul_one, pathSummand, he]
    have hm := monomialValue_mul_neg x e j
    change _ * _ * _ * _ * monomialValue x (e-j) =
      _ * (_ * monomialValue x e * _ * monomialValue x (-j))
    rw [← hm]
    ring
  · simp [h, pathSummand, mt hv.mpr h]

omit [Fintype K] in
private theorem size_product {τ J : Type*} (s : Finset J) (p : J → MvPolynomial τ K) (t : ℕ)
    (h : ∀ i ∈ s, circuitSize (p i) ≤ t) :
    circuitSize (∏ i ∈ s, p i) ≤ s.card*(t+1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (circuitSize_C (σ := τ) (1 : K)).le
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    have hs := ih fun j hj => h j (by simp [hj])
    have hh := h i (Finset.mem_insert_self ..)
    exact (circuitSize_binOp_le .mul ..).trans (by omega)

/-- Gate budget of the joint evaluator. It is polynomial in the chart gate
bound, the two coordinate counts and the bit widths of the field and the powers. -/
def entryGateBudget (charts coords chartSize qBits fieldBits w : ℕ) : ℕ :=
  5 + charts*(chartSize+5*qBits+1) + coords*(5*fieldBits+5*w+1)

/-- Gate count for one circuit with all exponents, both scalar factors, and the
grid point as variable inputs. -/
theorem circuitSize_entryPolynomial (φ : E →+* K) (q w s : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (hg : ∀ t, circuitSize (g t) ≤ s) :
    circuitSize (entryPolynomial φ q w g) ≤ entryGateBudget
      (Fintype.card ι) (Fintype.card (Option σ)) s (q-1).size (Fintype.card Kˣ-1).size w := by
  let A := EntryInput σ w
  have gc (t : ι) : circuitSize ((rename (Sum.inl : Option σ → A) (map φ (g t)))^(q-1)) ≤
      s+5*(q-1).size := by
    apply (circuitSize_power_le ..).trans
    apply Nat.add_le_add_right
    rw [rename_eq_aeval]
    exact (circuitSize_projection_le (fun i => Sum.inl (Sum.inl i)) _).trans
      ((circuitSize_map_le φ _).trans (hg t))
  let gprod : MvPolynomial A K := ∏ t, (rename Sum.inl (map φ (g t))) ^ (q-1)
  have hgp : circuitSize gprod ≤ Fintype.card ι * (s+5*(q-1).size+1) :=
    size_product Finset.univ _ _ (fun i _ => gc i)
  let term (i : Option σ) : MvPolynomial A K := binaryPower (X (.inl i)^(Fintype.card Kˣ-1)) w
    fun r => X (.inr (.inl (i,r)))
  have tc (i : Option σ) : circuitSize (term i) ≤ 5*(Fintype.card Kˣ-1).size+5*w := by
    let y : MvPolynomial A K := X (.inl i)^(Fintype.card Kˣ-1)
    obtain ⟨c,hc⟩ := circuitSize_spec y
    have hy : HasWire c.program y := ⟨c.output,hc⟩
    obtain ⟨u, _, v, h⟩ := binaryPower_wires c.program y hy w
      (fun r => X (.inr (.inl (i,r)))) (fun _ => hasWire_var c.program _)
    have := circuitSize_le_iff.mpr ⟨_, le_rfl, ⟨u,v⟩, h⟩
    refine this.trans (Nat.add_le_add_right ?_ _)
    simpa only [circuitSize_X, Nat.zero_add] using
      circuitSize_power_le (X (.inl i) : MvPolynomial A K) (Fintype.card Kˣ-1)
  have htp : circuitSize (∏ i, term i) ≤
      Fintype.card (Option σ) * (5*(Fintype.card Kˣ-1).size+5*w+1) :=
    size_product Finset.univ term _ (fun i _ => tc i)
  have hm (f g : MvPolynomial A K) : circuitSize (f*g) ≤ circuitSize f+circuitSize g+1 :=
    circuitSize_binOp_le .mul _ _
  change circuitSize (C _ * X _ * X _ * X _ * gprod * ∏ i, term i) ≤ _
  calc
    _ ≤ circuitSize (C _ * X _ * X _ * X _) + circuitSize gprod + 1 +
        circuitSize (∏ i, term i) + 1 := (hm ..).trans (by gcongr; exact hm ..)
    _ ≤ 3 + circuitSize gprod + 1 + circuitSize (∏ i, term i) + 1 := by
      gcongr
      apply (hm ..).trans
      simp only [circuitSize_X, Nat.add_zero]
      have h₂ := hm (C (((Fintype.card Kˣ : K)^Fintype.card (Option σ))⁻¹) * X (.inr (.inr 0)))
          (X (.inr (.inr 1)))
      have h₁ := hm (C (((Fintype.card Kˣ : K)^Fintype.card (Option σ))⁻¹)) (X (.inr (.inr 0)))
      simp only [circuitSize_C, circuitSize_X, Nat.add_zero] at h₁ h₂
      omega
    _ ≤ _ := by unfold entryGateBudget; omega

/-- The circuit selected before the row, column, or grid tuple is known computes all
their summands within the same gate bound. -/
theorem exists_entryCircuit (φ : E →+* K) (q w s : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (hg : ∀ t, circuitSize (g t) ≤ s)
    (hwidth : (q-1) * ∑ t, (g t).totalDegree < 2^w) :
    ∃ n ≤ entryGateBudget (Fintype.card ι) (Fintype.card (Option σ)) s
        (q-1).size (Fintype.card Kˣ-1).size w, ∃ c : Circuit K (EntryInput σ w) n,
      ∀ (a b : E) (e μ k : Exponent σ) (x : Option σ → Kˣ) (bits : Option σ → Fin w → Bool)
        (valid : Bool),
        (valid = true ↔ inShiftedBox e (sourceIndex q (k-μ)) ((q-1)*∑ t, (g t).totalDegree)) →
        (valid = true → ∀ i j, bits i j = ((sourceIndex q (k-μ) i - e i).toNat).testBit j.val) →
        c.eval id (entryAssignment x bits valid (φ a) (φ b)) =
          pathSummand φ q g a b e μ k x := by
  obtain ⟨c, hc⟩ := circuitSize_spec (entryPolynomial φ q w g)
  refine ⟨_, circuitSize_entryPolynomial φ q w s g hg, c, ?_⟩
  intro a b e μ k x bits valid hv hb
  let z := entryAssignment x bits valid (φ a) (φ b)
  have he : eval z c.polynomial = c.eval id z := by
    rw [Circuit.polynomial, Circuit.eval_hom]
    congr 1 <;> funext i <;> simp
  rw [← he, hc]
  exact eval_entryPolynomial φ q w g a b e μ k x bits valid hv hb hwidth

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueIndexScale

/-! # Binary multiplication of the Laurent index fields by the fixed extraction power -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueIndex

open VPVNP.VerifierNetwork ParseBatchSort ParseRecords
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {I : Type*} [Fintype I] {w : ℕ}

private def digit (q : ℕ) (i : I) : Fin w → Expr ((I × Fin w) ⊕ (I × Fin w)) :=
  let acc : Fin w → Expr ((I × Fin w) ⊕ (I × Fin w)) := fun j => .input (.inr (i,j))
  let src : Fin w → Expr ((I × Fin w) ⊕ (I × Fin w)) := fun j => .input (.inl (i,j))
  if q % 2 = 1 then addWord (doubleWord acc) src else doubleWord acc

/-- Horner multiplication of every word by the same fixed `t`-bit natural number.
Each Horner step has its own gates and shares the preceding accumulator. -/
noncomputable def scale (I : Type*) [Fintype I] (w : ℕ) :
    ℕ → ℕ → Frame (I × Fin w) (I × Fin w)
  | 0, _ => (Frame.initial id).step fun _ => .const false
  | t+1, q => (scale I w t (q / 2)).withInput.step fun (i,j) => digit q i j

/-- Horner multiplication recovers the exact natural product whenever it fits the word. -/
theorem scale_value (t q : ℕ) (x : I × Fin w → Bool) (i : I)
    (hq : q < 2^t) (h : q * value (fun j => x (i,j)) < 2^w) :
    value (fun j => (scale I w t q).eval x (i,j)) = q * value (fun j => x (i,j)) := by
  induction t generalizing q with
  | zero =>
    have : q = 0 := by simpa using hq
    subst q
    simp only [scale, Frame.step_eval, StatementCircuit.Expr.eval, Nat.zero_mul]
    simpa using bigValue_testBit w 0
  | succ t ih =>
    let a := value (fun j => x (i,j))
    let prev := scale I w t (q/2)
    let z := prev.withInput.eval x
    let acc : Fin w → Expr ((I × Fin w) ⊕ (I × Fin w)) := fun j => .input (.inr (i,j))
    let src : Fin w → Expr ((I × Fin w) ⊕ (I × Fin w)) := fun j => .input (.inl (i,j))
    have hm := Nat.mod_add_div q 2
    have he : q / 2 < 2^t := by rw [pow_succ] at hq; omega
    have hsmall : (q/2) * a ≤ q * a := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    have ha := ih (q/2) he (hsmall.trans_lt h)
    have hacc : wordValue z acc = (q/2) * a := by
      simpa [wordValue,z,acc,prev,StatementCircuit.Expr.eval,a] using ha
    have hsrc : wordValue z src = a := by simp [wordValue,z,src,a,StatementCircuit.Expr.eval]
    have hd : 2 * ((q/2) * a) ≤ q*a := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have hdouble := doubleWord_value z acc (by rw [hacc]; exact hd.trans_lt h)
    rw [hacc] at hdouble
    change value (fun j => ((prev.withInput.step (fun (k,l) => digit q k l)).eval x (i,j))) = q*a
    simp only [Frame.step_eval, digit]
    split_ifs with hp
    · change wordValue z (addWord (doubleWord acc) src) = q*a
      have heq : 2 * ((q/2)*a) + a = q*a := by
        calc
          _ = (2*(q/2)+1)*a := by ring
          _ = q*a := by congr 1; omega
      rw [addWord_value z _ _ (by rw [hdouble,hsrc,heq]; exact h),hdouble,hsrc,heq]
    · change wordValue z (doubleWord acc) = q*a
      rw [hdouble, ← Nat.mul_assoc]
      congr 1
      omega

omit [Fintype I] in
private theorem digit_size (q : ℕ) (i : I) (j : Fin w) :
    (digit q i j).size ≤ 64*(w+1) := by
  unfold digit
  split
  · exact (sumWord_size_le false _ _ 1 (fun l => doubleWord_size_le _ 1 (fun _ => le_rfl) l)
      (fun _ => le_rfl) j).trans (by omega)
  · exact (doubleWord_size_le _ 1 (fun _ => le_rfl) j).trans (by omega)

/-- All coordinate products use at most a cubic number of gates in word width and a
linear number in the number of input coordinates. -/
theorem scale_size (t q : ℕ) :
    (scale I w t q).size ≤ (t+1) * (Fintype.card I * w * (64*(w+1))) := by
  induction t generalizing q with
  | zero =>
    refine ((Frame.initial (id : I × Fin w → I × Fin w)).step_size_le _ 1
      (fun _ => le_rfl)).trans ?_
    simp only [Frame.initial_size,Fintype.card_prod,Fintype.card_fin,zero_add,one_mul,mul_one]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  | succ t ih =>
    have hh := (scale I w t (q/2)).withInput.step_size_le
      (fun (i,j) => digit q i j) (64*(w+1)) (fun (i,j) => digit_size q i j)
    simp only [Frame.withInput_size,Fintype.card_prod,Fintype.card_fin] at hh
    exact hh.trans ((Nat.add_le_add_right (ih (q/2)) _).trans_eq
      (Nat.succ_mul (t+1) _).symm)

end ResidueIndex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalEntry

/-!
# One residue entry per expanded contraction assignment

The final private guess in §11 produces a zero/one path count in the prime
field, even when the gadget value belongs to a larger finite field. A single
choice of coordinate extensions works for all substituted pins, live pins,
gadget coefficients and parameter exponents.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open ResidueBox ResidueFourier ResiduePins Module
open scoped BigOperators Classical

variable {σ β ι E K : Type*} [Fintype σ] [Fintype β] [Fintype ι]
    [Field E] [Field K] [Fintype K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- A parameter monomial carries no power of the distinguished curve coordinate `t`. -/
def parameterShift (μ : σ →₀ ℕ) : Exponent σ := Option.elim' 0 (fun i => (μ i : ℤ))

/-- Additive entry of the actual residue matrix at a chosen substituted row
and live column. Its parameter argument is the formal polynomial exponent. -/
noncomputable def entryWeight (B : Basis β (ZMod p) E) (H q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (μ : σ →₀ ℕ) (i j : Index β σ H) : E →+ ZMod p where
  toFun a := weights B H q hq g (.id E) (parameterShift μ) a i j
  map_zero' := by simp
  map_add' a b := by simp

variable {p}

/-- Binary guesses for the interpolation grid and final prime-residue
threshold, with invalid grid words contributing zero. -/
abbrev EntryChoices (σ K : Type*) [Fintype K] (p : ℕ) :=
  (Option σ → FieldWord K) × Fin (2 ^ Nat.clog 2 p)

/-- The contribution on a single branch of the entry reader, before
reduction modulo the characteristic. -/
noncomputable def entryBranch (B : Basis β (ZMod p) E)
    (φ : E →ₐ[ZMod p] K) (enc : K ≃ Fin (Fintype.card K))
    (projection : β → K →ₗ[ZMod p] ZMod p) {H : ℕ} (q : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (a : E) (μ : σ →₀ ℕ)
    (i j : Index β σ H) (guess : EntryChoices σ K p) : ℤ :=
  let v := wordValue enc (fun x => projection j.1
    (pathSummand φ.toRingHom q g a (B i.1) i.2.val (parameterShift μ) j.2.val x)) guess.1
  if guess.2.val < v.val then 1 else 0

omit [Fintype β] in
/-- The projected residue matrix entry equals the reduction of the signed
sum of its private entry branches. The coordinate extensions are selected
once, before the program is supplied with the two pin indices. -/
theorem exists_entry_reader (B : Basis β (ZMod p) E) (φ : E →ₐ[ZMod p] K)
    (enc : K ≃ Fin (Fintype.card K)) :
    ∃ projection : β → K →ₗ[ZMod p] ZMod p,
      (∀ j, (projection j).comp φ.toLinearMap = B.coord j) ∧
      ∀ (H q : ℕ) (hq : 0 < q) (g : ι → MvPolynomial (Option σ) E)
        (_ : (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ)
        (a : E) (μ : σ →₀ ℕ) (i j : Index β σ H),
        entryWeight p B H q hq g μ i j a =
          ((∑ guess, entryBranch B φ enc projection q g a μ i j guess : ℤ) : ZMod p) := by
  choose projection hproj hcount using fun j => entry_binary_count (ι := ι) (σ := σ) p φ (B.coord j) enc
  refine ⟨projection, hproj, ?_⟩
  intro H q hq g hwidth a μ i j
  change B.coord j.1 ((rowPolynomial q hq g _ a (B i.1) i.2.val (parameterShift μ)).coeff j.2.val) = _
  rw [hcount j.1 q hq g a (B i.1) i.2.val (parameterShift μ) j.2.val hwidth]
  rw [Fintype.sum_prod_type]
  push_cast
  simp only [entryBranch, Int.cast_ite, Int.cast_one, Int.cast_zero]
  rfl

end Diagonal

end BorderVNP
end Computability
end OAI

end
