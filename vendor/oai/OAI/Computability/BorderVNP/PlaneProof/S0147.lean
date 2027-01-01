module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0137
public import OAI.Computability.BorderVNP.PlaneProof.S0138
public import OAI.Computability.BorderVNP.PlaneProof.S0088
public import OAI.Computability.BorderVNP.PlaneProof.S0082
public import OAI.Computability.BorderVNP.PlaneProof.S0128
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import OAI.Computability.BorderVNP.PlaneProof.S0068
public import OAI.Computability.BorderVNP.PlaneProof.S0129
public import OAI.Computability.BorderVNP.PlaneProof.S0136
public import OAI.Computability.BorderVNP.PlaneProof.S0090

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamSiteBudget

/-! # Elementary clock for an entire signed processor instruction segment

Each successful instruction includes physical dispatch, its actual callback and
the timestamp reset. Their costs add over a block. Both the number of calls and
the total number of burst words are bounded by the block's logical charge.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Work

open VPVNP Filter

/-- Total physical stack-instruction bound for a given block of local events. -/
def chunkBudget (w m g fuel : ℕ) (es : List (TeamRAM.Event w)) : ℕ :=
  (es.map fun e => instructionBudget w m g fuel e.action.extra).sum

@[simp] theorem chunkBudget_nil (w m g fuel : ℕ) :
    chunkBudget w m g fuel ([] : List (TeamRAM.Event w)) = 0 := rfl

@[simp] theorem chunkBudget_cons (w m g fuel : ℕ) (e : TeamRAM.Event w) (es : List (TeamRAM.Event w)) :
    chunkBudget w m g fuel (e::es) = instructionBudget w m g fuel e.action.extra + chunkBudget w m g fuel es := rfl

/-- Per logical tick, bound the instruction's overhead, native clock and data movement. -/
def tickBudget (w m g fuel : ℕ) : ℕ :=
  instructionBudget w m g fuel 0 + (2*g+4)*w

theorem step_le_ticks (w m g fuel q : ℕ) :
    instructionBudget w m g fuel q ≤ (1+q)*tickBudget w m g fuel := by
  unfold tickBudget instructionBudget eventBudget
  ring_nf
  omega

/-- Total elementary cost follows from the same sum of `1+q` that is checked
by the real instruction clock. No separate bound on the number of probes is needed. -/
theorem chunk_le_ticks {w : ℕ} (m g fuel : ℕ) (es : List (TeamRAM.Event w)) :
    chunkBudget w m g fuel es ≤ TeamTapeHandoff.cost es * tickBudget w m g fuel := by
  induction es with
  | nil => simp [TeamTapeHandoff.cost,RAMBuckets.cost]
  | cons e es ih =>
    rw [chunkBudget_cons,show TeamTapeHandoff.cost (e::es) = 1+e.action.extra+TeamTapeHandoff.cost es from rfl,
      Nat.add_mul]
    exact Nat.add_le_add (step_le_ticks ..) ih

/-- The terminal fetch and possible deterministic range rejection. -/
def closeBudget (w : ℕ) : ℕ :=
  1050*(w+1)^2 + 1 + TeamBurstCallback.rejectCost w

/-- Fixed coefficient for the per-tick estimate of this machine, independent of
word width, processor index, register values and the choices made on the path. -/
def coefficient (m g : ℕ) := 7000 + 2*g + 12*(m*g)

private theorem tick_budget_le {w n fuel : ℕ} (m g : ℕ) (hn : 1 ≤ n) (hw : w ≤ n) (hf : fuel ≤ n^25+1) :
    tickBudget w m g fuel ≤ coefficient m g * n^25 := by
  have one : 1 ≤ n^25 := one_le_pow₀ hn
  have lin : n ≤ n^25 := Nat.le_self_pow (by decide) n
  have sq : n^2 ≤ n^25 := Nat.pow_le_pow_right hn (by decide)
  have le1 : w+1 ≤ 2*n := by omega
  have le2 : (w+1)^2 ≤ 4*n^2 := by simpa only [mul_pow, Nat.reducePow] using Nat.pow_le_pow_left le1 2
  have h₁ : 1050*(w+1)^2 ≤ 4200*n^25 := by
    calc _ ≤ 1050*(4*n^2) := Nat.mul_le_mul_left _ le2
         _ ≤ 1050*(4*n^25) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sq)
         _ = _ := by ring
  have h₂ : 1200*(w+1) ≤ 2400*n^25 := by omega
  have h₃ : (fuel+1)*(3*(m*g)+2) ≤ (3*n^25)*(3*(m*g)+2) :=
    Nat.mul_le_mul_right _ (by omega)
  have h₄ : (2*g+4)*w ≤ (2*g+4)*n^25 := Nat.mul_le_mul_left _ (hw.trans lin)
  have h₅ : 2*(m*g)+20 ≤ (2*(m*g)+20)*n^25 := Nat.le_mul_of_pos_right _ (by omega)
  unfold tickBudget instructionBudget eventBudget coefficient
  simp only [Nat.zero_add,Nat.mul_one,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
  ring_nf at h₁ h₂ h₃ h₄ h₅ ⊢
  omega

private theorem close_le {w n : ℕ} (hn : 1 ≤ n) (hw : w ≤ n) : closeBudget w ≤ 4500*n^25 := by
  have one : 1 ≤ n^25 := one_le_pow₀ hn
  have lin : n ≤ n^25 := Nat.le_self_pow (by decide) n
  have sq : n^2 ≤ n^25 := Nat.pow_le_pow_right hn (by decide)
  have lin' : w+1 ≤ 2*n := by omega
  have sq' : (w+1)^2 ≤ 4*n^2 := by simpa only [mul_pow,Nat.reducePow] using Nat.pow_le_pow_left lin' 2
  unfold closeBudget TeamBurstCallback.rejectCost
  omega

/-- Every admitted local path, including its terminal fetch, fits a fixed multiple
of the twenty-sixth power of the input length. A private native step bound of
`n^25` may use `n^25+1` clock checks to include the final halt. -/
theorem chunk_budget_le {w n fuel : ℕ} (m g : ℕ) (es : List (TeamRAM.Event w)) (hn : 1 ≤ n)
    (hw : w ≤ n) (hf : fuel ≤ n^25+1) (logical : TeamTapeHandoff.cost es ≤ n) :
    chunkBudget w m g fuel es + closeBudget w ≤ (coefficient m g+4500)*n^26 := by
  have h := (chunk_le_ticks m g fuel es).trans (Nat.mul_le_mul logical (tick_budget_le m g hn hw hf))
  have close := (close_le hn hw).trans (Nat.mul_le_mul_left 4500 (Nat.pow_le_pow_right hn (by decide : 25 ≤ 26)))
  calc
    _ ≤ n * (coefficient m g*n^25) + 4500*n^26 := Nat.add_le_add h close
    _ = _ := by ring

/-- The width, events, native clock, and all choices may vary with the site. Only
the fixed tape architecture contributes to the threshold for the physical bound. -/
theorem eventually_chunk_budget (m g : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {w fuel : ℕ} (es : List (TeamRAM.Event w)), w ≤ n →
      fuel ≤ n^25+1 → TeamTapeHandoff.cost es ≤ n → chunkBudget w m g fuel es + closeBudget w ≤ n^27 := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (coefficient m g+4500)] with n hn hc
  intro w fuel es hw hf bound
  calc
    _ ≤ (coefficient m g+4500)*n^26 := chunk_budget_le m g es hn hw hf bound
    _ ≤ n*n^26 := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

end TeamSite.Work

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteSupplyBank

/-! # Exact register banks on every processor clock exit

This calculation covers admitted callbacks even when their arithmetic guard or
private address check subsequently fails. On all earlier refusals the complete
physical word bank is restored to its fetch representation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP BurstRAM RAMTape TeamTapeHandoff

variable {w p r k a : ℕ}

/-- Physical register bank returned by the guarded fetch. -/
abbrev outputBank (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) :=
  (TeamLocalClock.Loop.result P pub s c.block c.global c.elapsed c.cap).2

private def expected (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) : TeamLocalClock.Loop.Exit p r a → Stacks (TeamLocalClock.Port r k)
  | .callback _ => (c.charge (opcodeBurst P s).val).callbackBank pub (TeamOpcode.prepare P pub s).2.reg c.first
  | _ => c.bank pub s

private theorem guarded (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) (q : Word w) (burst : q = opcodeBurst P s) :
    let result := TeamLocalClock.Loop.afterGuard P pub s c.block c.global c.elapsed q c.cap
    result.2 = expected P pub s c result.1 := by
  intro result
  cases h : decision c.block.val c.global.val q.val with
  | handoff | reject => simp [result,TeamLocalClock.Loop.afterGuard,h,expected,Window.bank]
  | execute =>
    simp only [result,TeamLocalClock.Loop.afterGuard,h,expected]
    funext u
    obtain ⟨persist,writes⟩ := prepared_clean P pub s
    cases u with
    | isa j => simp [TeamLocalClock.banks, Window.callbackBank, ISA.configBank,persist,writes]
    | meter j => simp [TeamLocalClock.banks, Window.callbackBank,Window.charge,burst]
    | stamp | copyScratch | maxBurst => rfl

private theorem bank_exit (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) :
    outputBank P pub s c = expected P pub s c (exit P pub s c) := by
  have burst := kind_burst P s
  cases h : TeamLocalClock.Loop.kind P s.pc with
  | accept | reject => simp [outputBank,exit,TeamLocalClock.Loop.result,h,expected,Window.bank]
  | ordinary =>
    exact (show (TeamLocalClock.Loop.result P pub s c.block c.global c.elapsed c.cap).2 = _ by
      simpa only [outputBank,exit,TeamLocalClock.Loop.result,h] using guarded P pub s c 0 (by simpa only [h] using burst))
  | burst len =>
    by_cases cap : s.reg len ≤ c.cap
    · simpa only [outputBank,exit,TeamLocalClock.Loop.result,h,cap,↓reduceIte] using
        guarded P pub s c (s.reg len) (by simpa only [h] using burst)
    · simp [outputBank,exit,TeamLocalClock.Loop.result,h,cap,expected,Window.bank]

/-- Terminal acceptance, a refused handoff, and pre-instruction rejection each preserve
the complete architectural registers and both countdowns. -/
theorem noncallback_bank (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w)
    (terminal : ∀ out, exit P pub s c ≠ .callback out) :
    outputBank P pub s c = c.bank pub s := by
  rw [bank_exit]
  cases h : exit P pub s c with
  | accepted | reject | handoff => rfl
  | callback out => exact (terminal out h).elim

/-- Every admitted callback sees the prepared architecture, charged clock and exact
first-probe word. No valid-event or positive-sign hypothesis is required. -/
theorem callback_bank (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) (out : TeamOpcode.Exit p r a)
    (admitted : exit P pub s c = .callback out) :
    outputBank P pub s c = (c.charge (opcodeBurst P s).val).callbackBank pub (TeamOpcode.prepare P pub s).2.reg c.first := by
  rw [bank_exit,admitted]; rfl

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteSupplyDeterminism

/-! # Uniqueness of finite signed processor paths

The complete finite spelling of a stopped processor path determines its events,
end state, final countdown and verdict. All extensions of that spelling follow
the same path, including when the terminal callback rejects.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape BurstRAM TeamSiteEvents TeamSiteChoices

variable {Q Γ : Type} {w p r k a m g : ℕ} {P : TeamOpcode.Program p r k a}
  {pub : Fin k → Word w} {lib : Fin a → Macro Q Γ m g} {fuel cap : ℕ}
  {s last : TeamOpcode.State w p r} {c fin : Window w} {supply : Supply}
  {es : List (TeamRAM.Event w)} {verdict : Verdict}

/-- A failed callback is independent of the infinite choices beyond the stopped trace. -/
theorem Invalid.generate_none {bank : PrivateRAM.LogConfig w p r} {out : TeamOpcode.Exit p r a}
    (reason : Invalid bank out) (sup : Supply) : generate lib fuel cap bank out sup = none := by
  cases reason with
  | nativeReject | nativeReturn => rfl
  | badAddress j addr len pc bad =>
    simp [generate,TeamOpcode.Exit.action, TeamRAM.Instr.action,Nat.not_le.mpr bad]

/-- Any other branch supply with the consumed spelling has the identical stopped execution. -/
theorem Run.on_prefix (h : Run P pub lib fuel s c supply es last fin verdict) (other : Supply)
    (hp : Prefix other (chunkBits es)) : Run P pub lib fuel s c other es last fin verdict := by
  induction h generalizing other with
  | accept t => exact .accept t
  | handoff t => exact .handoff t
  | rejectGuard t => exact .rejectGuard t
  | rejectCallback t _ reason => exact .rejectCallback t (reason.generate_none other) reason
  | cons admit decoded fits _ ih =>
    obtain ⟨this, rest⟩ := (prefix_append ..).mp hp
    obtain ⟨act,advance,cap,_⟩ := (decode_iff ..).mp decoded
    exact .cons admit ((decode_iff ..).mpr ⟨act,advance,cap,this⟩) fits (ih _ rest)

/-- A supplied stream determines one event history, architectural endpoint, clock and verdict. -/
theorem Run.determined (first : Run P pub lib fuel s c supply es last fin verdict)
    {es' last' fin' verdict'} (other : Run P pub lib fuel s c supply es' last' fin' verdict') :
    es = es' ∧ last = last' ∧ fin = fin' ∧ verdict = verdict' := by
  induction first generalizing es' last' fin' verdict' with
  | accept t =>
    cases other <;> first | exact ⟨rfl,rfl,rfl,rfl⟩ | grind only
  | handoff t =>
    cases other <;> first | exact ⟨rfl,rfl,rfl,rfl⟩ | grind only
  | rejectGuard t =>
    cases other <;> first | exact ⟨rfl,rfl,rfl,rfl⟩ | grind only
  | rejectCallback t f inv =>
    cases other <;> first | exact ⟨rfl,rfl,rfl,rfl⟩ | grind only
  | cons t hd fits run ih =>
    cases other with
    | accept | handoff | rejectGuard | rejectCallback => grind only
    | cons t' hd' fits' tail =>
      obtain rfl := Option.some.inj (hd.symm.trans hd')
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl,rfl,rfl⟩

/-- Equal complete physical choice spellings give equal native stopped traces even
when they are witnessed with different infinite extensions. -/
theorem Run.of_same_bits (first : Run P pub lib fuel s c supply es last fin verdict)
    {otherSupply es' last' fin' verdict'} (other : Run P pub lib fuel s c otherSupply es' last' fin' verdict')
    (bits : chunkBits es = chunkBits es') : es = es' ∧ last = last' ∧ fin = fin' ∧ verdict = verdict' :=
  (first.on_prefix otherSupply (bits ▸ other.prefix)).determined other

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACallPrivate

/-!
# Private cell bytecode at directory call sites

Slot zero runs the three-stack bytecode interpreter on the little-endian bits of
the words fetched at the owned row. Its finite multitape table uses two native
transitions per continuing stack instruction. A directory return retains a
bounded path of this table for every owned row, including zero-weight halts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM TeamPrivateTape TeamPrivateFragment

namespace PrivateCell

/-- One symbol tape per stack of the cell bytecode interpreter. -/
abbrev tapeCount := Fintype.card CellMacro.Port

/-- One bit plane for each of blank, zero and one in the one-hot encoding. -/
abbrev symbolWidth := Fintype.card (Option Bool)

/-- The physical tape numbers of the three stack ports. -/
noncomputable def ports := Fintype.equivFin CellMacro.Port

/-- Blank is distinct from both input digits. -/
noncomputable def alphabet : Alphabet (Option Bool) symbolWidth := Alphabet.ofFintype none

/-- The fixed native table decoding the signed bytecode. -/
noncomputable def table := CellMacro.StackTape.table ports CellMacro.code CellMacro.negative

/-- The interpreter starts at fetch with all guards passing and positive sign. -/
def start : CellMacro.StackTape.Control CellMacro.State tapeCount :=
  .ready (⟨true, false⟩, .fetch)

/-- The native clock pays twice the stack budget bound on the serialized word interval. -/
def fuel (w len : ℕ) := 2 * (5 * (len * w) + 2)

/-- A path accepted by the private compiler with these fixed tape dimensions. -/
abbrev CompilerPath (w : ℕ) :=
  TeamPrivateClock.Path (CellMacro.StackTape.Control CellMacro.State tapeCount)
    (Option Bool) tapeCount symbolWidth w

/-- The bit planes installed at native entry for a given RAM burst. -/
noncomputable def initial {w : ℕ} (words : List (Word w)) :=
  tracks alphabet (input alphabet.blank some (ports .stream) (TeamPrivateCall.inputBits words))

/-- Signed replay of the private routine on the words delivered by the call opcode. -/
noncomputable def interpret {w : ℕ} (words : List (Word w)) (bits : List Bool) : Option TeamRAM.Sign :=
  (TeamPrivateCall.evaluate (trackTable alphabet table) (fuel w words.length) start
    (initial words) bits).map fun result => TeamPrivateCall.sign result.1

/-- Install the cell validator in slot zero of the RAM's private routines. -/
noncomputable def install {w : ℕ} (routines : TeamOpcode.Macros w 8) : TeamOpcode.Macros w 8 :=
  Function.update routines 0 interpret

/-- On a burst of its declared length, the installed opcode is precisely the
finite-alphabet call with the clock computed from the actual width and length. -/
theorem advance {w : ℕ} {S : Type*} (a : Word w) (len : ℕ) (next : S)
    (words : List (Word w)) (bits : List Bool) :
    (TeamRAM.Instr.call a len interpret next).advance bits words =
      (TeamPrivateCall.call alphabet some (ports .stream) table start (fuel w len)
        a len next).advance bits words := by
  by_cases h : words.length = len <;>
    simp [TeamRAM.Instr.advance, TeamPrivateCall.call, interpret, initial, h]

/-- Slot zero returns exactly the sign of a native path on the supplied words. -/
theorem interpret_iff {w : ℕ} (words : List (Word w)) (bits : List Bool) (s : TeamRAM.Sign) :
    interpret words bits = some s ↔ ∃ t < fuel w words.length, ∃ o u,
      TeamPrivateFragment.Run (trackTable alphabet table) t start (initial words) bits o u ∧
        TeamPrivateCall.sign o = s := by
  have spec := TeamPrivateCall.call_advance_iff alphabet some (ports .stream) table start
    (fuel w words.length) (0 : Word w) words.length () words bits s
  rw [← advance] at spec
  simpa [TeamRAM.Instr.advance, initial] using spec

/-- On a burst containing a complete bytecode stream the native clock suffices
for all branches and the native signed multiplicity is the bytecode value. -/
theorem bytecode_value {w : ℕ} (words : List (Word w)) (ops : List CellMacro.Op)
    (encoding : TeamPrivateCall.inputBits words = CellMacro.stream ops) :
    TeamPrivateValue.Stops (trackTable alphabet table) (fuel w words.length) start (initial words) ∧
      paths (trackTable alphabet table) (fuel w words.length) start (initial words) =
        CellMacro.value ops ⟨true, false⟩ [] := by
  let clock := 5 * (words.length * w) + 2
  have budget : CellMacro.budget ops ≤ clock := by
    simpa only [← encoding, TeamPrivateCall.inputBits_length] using CellMacro.budget_le ops
  have vm := CellMacro.execute ops ⟨true, false⟩ [] clock budget
  let ts := input (none : Option Bool) some (ports .stream) (TeamPrivateCall.inputBits words)
  have stack : CellMacro.StackTape.values ports ts = CellMacro.bank (CellMacro.stream ops) [] [] := by
    rw [CellMacro.StackTape.values_input, encoding]
    funext k
    cases k <;> simp [CellMacro.bank]
  have sim := CellMacro.StackTape.simulation ports CellMacro.code CellMacro.negative clock
    (⟨true, false⟩, .fetch) ts
  rw [stack] at sim
  exact ⟨(TeamPrivateValue.track_stops_iff ..).2 (sim.1.2 vm.1),
    (track_paths alphabet table _ start ts).trans (sim.2.trans vm.2)⟩

end PrivateCell

variable {w : ℕ}

/-- A path starts on the increasing-address burst of its own directory row. -/
structure Frame.PrivatePath (f : Frame) (m : Memory w) (i : ℕ) where
  /-- Native transitions before the final halt check. -/
  time : ℕ
  /-- Time must leave one clock tick for that check. -/
  within : time < PrivateCell.fuel w (m (f.address i + 2)).val
  /-- Exact choices of this path, including guesses with equal successor states. -/
  choices : List Bool
  /-- Rejection or a signed accepting halt. -/
  sign : Option Bool
  /-- The binary tracks at the halt. -/
  finalTapes : Fin (PrivateCell.tapeCount * PrivateCell.symbolWidth) → Track
  /-- Execution of the fixed cell table on this row's live argument words. -/
  run : TeamPrivateFragment.Run (trackTable PrivateCell.alphabet PrivateCell.table) time
    PrivateCell.start (PrivateCell.initial (TeamRAM.previous m (f.burst m i))) choices sign finalTapes

/-- A native choice string fixes the running time, return sign and final tape state. -/
theorem unique_run {Q : Type*} {d : ℕ} {P : Table Q d} {t n q bs o u}
    (a : Run P n q t bs o u) {n' o' u'} (b : Run P n' q t bs o' u') :
    n = n' ∧ o = o' ∧ u = u' := by
  induction a generalizing n' o' u' with
  | stop h =>
    cases b <;> rename_i h' <;> simp_all
  | one h _ ih =>
    cases b with
    | stop h' => simp_all
    | one h' b =>
      rw [h] at h'
      cases h'
      exact (ih b).imp_left (congrArg Nat.succ)
    | two _ h' _ => simp_all
  | two bit h _ ih =>
    cases b with
    | one h' _ => simp_all
    | two _ h' b =>
      rw [h] at h'
      cases h'
      exact (ih b).imp_left (congrArg Nat.succ)

/-- Fixing the private choice string fixes the native time, signed halt and final tapes. -/
theorem Frame.PrivatePath.eq_of_choices {w : ℕ} {f : Frame} {m : Memory w} {i : ℕ}
    (a b : f.PrivatePath m i) (h : a.choices = b.choices) : a = b := by
  obtain ⟨n, hn, bs, o, u, ha⟩ := a
  obtain ⟨n', hn', bs', o', u', hb⟩ := b
  change bs = bs' at h
  subst bs'
  obtain ⟨rfl, rfl, rfl⟩ := unique_run ha hb
  rfl

/-- The exact private event payload recorded by the outer RAM. -/
def Frame.PrivatePath.outcome {f : Frame} {m : Memory w} {i : ℕ} (p : f.PrivatePath m i) : Outcome :=
  (p.choices, TeamPrivateCall.sign p.sign)

/-- The native path, with its read words, is also a replayable path of the
private two-tape compiler and carries its elementary replay cost. -/
noncomputable def Frame.PrivatePath.toPath {f : Frame} {m : Memory w} {i : ℕ}
    (p : f.PrivatePath m i) : PrivateCell.CompilerPath w :=
  ⟨PrivateCell.alphabet, some, PrivateCell.ports .stream, PrivateCell.table, PrivateCell.start,
    TeamRAM.previous m (f.burst m i), p.time, p.choices, p.sign, p.finalTapes, p.run⟩

/-- An owned row needs a fitting interval and a typed private execution on precisely
that interval. A nonowner skips the row. -/
theorem Frame.valid_private_iff (f : Frame) (m : Memory w) (routines : TeamOpcode.Macros w 8)
    (i : ℕ) (x : Option Outcome) :
    f.Valid m (PrivateCell.install routines) i x ↔
      if (m (f.address i)).val = f.team then
        (m (f.address i + 1)).val + (m (f.address i + 2)).val ≤ 2^w ∧
          ∃ p : f.PrivatePath m i, x = some p.outcome
      else x = none := by
  unfold Valid
  split
  · have len : (TeamRAM.previous m (f.burst m i)).length = (m (f.address i + 2)).val := by
      simp [burst, TeamRAM.previous]
    simp only [PrivateCell.install, Function.update_self, PrivateCell.interpret_iff, len]
    constructor
    · rintro ⟨⟨bits, s⟩, rfl, fits, t, ht, o, u, hr, hs⟩
      exact ⟨fits, ⟨t, ht, bits, o, u, hr⟩, congrArg (fun z => some (bits, z)) hs.symm⟩
    · rintro ⟨fits, p, rfl⟩
      exact ⟨p.outcome, rfl, fits, p.time, p.within, p.sign, p.finalTapes, p.run, rfl⟩
  · rfl

/-- Consecutive rows carry their own path types. Only the owning team can
construct a call, and a skipped row carries no private choices. -/
inductive Frame.PrivatePaths (f : Frame) (m : Memory w) : ℕ → List (Option Outcome) → Type
  | nil (i : ℕ) : f.PrivatePaths m i []
  | skip {i xs} (other : (m (f.address i)).val ≠ f.team) (tail : f.PrivatePaths m (i+1) xs) :
      f.PrivatePaths m i (none :: xs)
  | call {i xs} (owner : (m (f.address i)).val = f.team)
      (fits : (m (f.address i + 1)).val + (m (f.address i + 2)).val ≤ 2^w)
      (path : f.PrivatePath m i) (tail : f.PrivatePaths m (i+1) xs) :
      f.PrivatePaths m i (some path.outcome :: xs)

private theorem privatePaths_heq {w : ℕ} {f : Frame} {m : Memory w} {i : ℕ} {xs ys}
    (p : f.PrivatePaths m i xs) (q : f.PrivatePaths m i ys) (h : xs = ys) : HEq p q := by
  induction p generalizing ys with
  | nil =>
    cases q with
    | nil => rfl
    | skip | call => cases h
  | skip other tail ih =>
    cases q with
    | nil | call => cases h
    | skip _ tail' =>
      obtain ⟨_, he⟩ := List.cons.inj h
      cases he
      cases eq_of_heq (ih tail' rfl)
      rfl
  | call owner fits p tail ih =>
    cases q with
    | nil | skip => cases h
    | call _ _ p' tail' =>
      obtain ⟨he, htail⟩ := List.cons.inj h
      have hp := p.eq_of_choices p' (congrArg Prod.fst (Option.some.inj he))
      subst p'
      cases htail
      cases eq_of_heq (ih tail' rfl)
      rfl

/-- An outcome list fixes every private path, so typed replay introduces no multiplicity. -/
instance {w : ℕ} {f : Frame} {m : Memory w} {i : ℕ} {xs} : Subsingleton (f.PrivatePaths m i xs) :=
  ⟨fun p q => eq_of_heq (privatePaths_heq p q rfl)⟩

/-- The owned rows yield the list of private compiler paths in call order. -/
noncomputable def Frame.PrivatePaths.calls {f : Frame} {m : Memory w} {i : ℕ} {xs} :
    f.PrivatePaths m i xs → List (PrivateCell.CompilerPath w)
  | .nil _ => []
  | .skip _ tail => tail.calls
  | .call _ _ p tail => p.toPath :: tail.calls

/-- The replayable paths have exactly the payloads of the owned rows. -/
theorem Frame.PrivatePaths.calls_outcomes {f : Frame} {m : Memory w} {i : ℕ} {xs}
    (ps : f.PrivatePaths m i xs) :
    ps.calls.map (fun p => (p.choices, TeamPrivateCall.sign p.sign)) = xs.filterMap id := by
  induction ps with
  | nil => rfl
  | skip _ _ ih => exact ih
  | call _ _ p _ ih => exact congrArg (List.cons p.outcome) ih

/-- Directory admission at any starting index is equivalent to a row-indexed
list of paths of the actual native table. -/
theorem Frame.admitted_private_iff (f : Frame) (m : Memory w) (routines : TeamOpcode.Macros w 8)
    (i : ℕ) (xs : List (Option Outcome)) :
    f.Admitted m (PrivateCell.install routines) i xs ↔ Nonempty (f.PrivatePaths m i xs) := by
  induction xs generalizing i with
  | nil => exact ⟨fun _ => ⟨.nil i⟩, fun _ => trivial⟩
  | cons x xs ih =>
    rw [Admitted, f.valid_private_iff, ih]
    constructor
    · rintro ⟨valid, ⟨tail⟩⟩
      split at valid
      · rename_i owner
        obtain ⟨fits, p, rfl⟩ := valid
        exact ⟨.call owner fits p tail⟩
      · rename_i other
        subst x
        exact ⟨.skip other tail⟩
    · rintro ⟨ps⟩
      cases ps with
      | skip other tail => exact ⟨by simp [other], ⟨tail⟩⟩
      | call owner fits p tail => exact ⟨by simpa only [owner, ite_true] using And.intro fits ⟨p, rfl⟩, ⟨tail⟩⟩

/-- The native directory executable returns exactly the event histories of these
row-indexed paths on the live argument words. -/
theorem execute_private_directory_iff {pub : Arg → Word w} (routines : TeamOpcode.Macros w 8)
    {s : Bank w} {m : Memory w} (frameFit : (pub 0).val + 15 < 2^w)
    (space : (Frame.ofMemory pub m).base + 3*(Frame.ofMemory pub m).count ≤ 2^w) {bits es} :
    TeamRAM.execute (callOwnedCells.program.fetch pub (PrivateCell.install routines)) ⟨0,s⟩ m bits = some es ↔
      es.map TeamRAM.Event.choices = bits ∧ ∃! xs : List (Option Outcome),
        xs.length = (Frame.ofMemory pub m).count ∧ Nonempty ((Frame.ofMemory pub m).PrivatePaths m 0 xs) ∧
        es = setupTrace pub m ++ (Frame.ofMemory pub m).scanTrace m 0 xs := by
  simpa only [Frame.admitted_private_iff] using
    (execute_directory_iff (s := s) (macros := PrivateCell.install routines) (bits := bits) (es := es) frameFit space)

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACallProduct

/-! # Summing the actual signed paths at owned cells

The finite choice set of a private routine supplies one factor per owned row.
The full instruction trace is injective in those choices. Thus the sum of the
products of the signs over distinct complete RAM histories is the product of
the individual private path sums.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ}

/-- An optional row outcome contributes one for a skipped cell, and its returned sign otherwise. -/
def outcomeValue : Option Outcome → ℤ
  | none => 1
  | some o => o.2.value

/-- Give a list a head element while keeping both factors recoverable. -/
private def prependEmb {α : Type*} : α × List α ↪ List α :=
  ⟨fun (x,xs) => x :: xs, fun ⟨_,_⟩ ⟨_,_⟩ e => Prod.ext (List.cons.inj e).1 (List.cons.inj e).2⟩

private theorem prepend_apply {α : Type*} (x : α) (xs : List α) : prependEmb (x,xs) = x::xs := rfl

/-- Cartesian products of the independent, row-indexed choices. -/
def rowProducts (rows : ℕ → Finset (Option Outcome)) : ℕ → ℕ → Finset (List (Option Outcome))
  | _, 0 => {[]}
  | i, n+1 => (rows i ×ˢ rowProducts rows (i+1) n).map prependEmb

/-- Choices for this row come from the installed macro on its actual arguments. -/
def Frame.rowOptions (f : Frame) (m : Memory w) (choices : List (Word w) → Finset Outcome)
    (i : ℕ) : Finset (Option Outcome) :=
  if (m (f.address i)).val = f.team then
    if (m (f.address i+1)).val + (m (f.address i+2)).val ≤ 2^w then
      (choices (TeamRAM.previous m (f.burst m i))).map ⟨some, Option.some_injective _⟩
    else ∅
  else {none}

private theorem row_mem {f : Frame} {m : Memory w} {choices : List (Word w) → Finset Outcome}
    {macros : TeamOpcode.Macros w 8} (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2)
    (i : ℕ) (x : Option Outcome) : x ∈ f.rowOptions m choices i ↔ f.Valid m macros i x := by
  unfold Frame.rowOptions Frame.Valid
  split
  · split
    · rename_i fits
      cases x <;> simp [spec,fits,eq_comm]
    · simp_all
  · simp

/-- The product enumeration gives all and only the native row outcomes for the chosen interval. -/
theorem Frame.mem_rowProducts {f : Frame} {m : Memory w} {choices : List (Word w) → Finset Outcome}
    {macros : TeamOpcode.Macros w 8} (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2)
    (i n : ℕ) (xs : List (Option Outcome)) :
    xs ∈ rowProducts (f.rowOptions m choices) i n ↔ xs.length = n ∧ f.Admitted m macros i xs := by
  induction n generalizing i xs with
  | zero =>
    cases xs <;> simp [rowProducts,Admitted]
  | succ n ih =>
    cases xs <;> simp [rowProducts, prepend_apply, Finset.mem_product, row_mem spec, ih,
      Admitted, and_left_comm, and_assoc, and_comm]

/-- The sum of the products factors as the product of the row sums. -/
theorem sum_rowProducts (rows : ℕ → Finset (Option Outcome)) (i n : ℕ) :
    ∑ xs ∈ rowProducts rows i n, (xs.map outcomeValue).prod =
      ((List.range' i n).map fun j => ∑ x ∈ rows j, outcomeValue x).prod := by
  induction n generalizing i with
  | zero => simp [rowProducts]
  | succ n ih =>
    simp only [rowProducts, Finset.sum_map, prepend_apply,
      Finset.sum_product, List.map_cons, List.prod_cons, ← Finset.mul_sum, ih,
      ← Finset.sum_mul, List.range'_succ]

/-- Enumerate the actual chronological directory traces as a finite set. -/
noncomputable def Frame.histories (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (choices : List (Word w) → Finset Outcome) : Finset (List (TeamRAM.Event w)) := by
  classical
  exact (rowProducts (f.rowOptions m choices) 0 f.count).image
    (fun xs => setupTrace pub m ++ f.scanTrace m 0 xs)

/-- These finite histories are precisely the accepting executions of the actual directory,
including the exact input choice tape. -/
theorem Frame.mem_histories {pub : Arg → Word w} {m : Memory w} {s : Bank w}
    {choices : List (Word w) → Finset Outcome} {macros : TeamOpcode.Macros w 8}
    (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2)
    (frameFit : (pub 0).val+15 < 2^w)
    (room : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (es : List (TeamRAM.Event w)) :
    es ∈ (Frame.ofMemory pub m).histories pub m choices ↔
      TeamRAM.execute (callOwnedCells.program.fetch pub macros) ⟨0,s⟩ m
        (es.map TeamRAM.Event.choices) = some es := by
  classical
  rw [histories, Finset.mem_image, execute_directory_iff frameFit room, and_iff_right rfl]
  constructor
  · rintro ⟨xs,hx,rfl⟩
    obtain ⟨len,ad⟩ := (mem_rowProducts spec ..).1 hx
    refine ⟨xs,⟨len,ad,rfl⟩,?_⟩
    rintro ys ⟨ly,ay,eq⟩
    exact scanTrace_inj _ _ _ ay ad (ly.trans len.symm) (List.append_cancel_left eq.symm)
  · rintro ⟨xs,⟨len,ad,he⟩,_⟩
    exact ⟨xs,(mem_rowProducts spec ..).2 ⟨len,ad⟩,he.symm⟩

private theorem opt_prod (xs : List (Option Outcome)) :
    ((xs.filterMap id).map (TeamRAM.Sign.value ∘ Prod.snd)).prod = (xs.map outcomeValue).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [outcomeValue] at ih ⊢ <;> first | exact ih | exact Or.inl ih

/-- The sum of actual native history weights is exactly the product of the per-row
path sums, with the canonical unit value on skipped cells. -/
theorem Frame.sum_histories {pub : Arg → Word w} {f : Frame} {m : Memory w}
    {choices : List (Word w) → Finset Outcome} {macros : TeamOpcode.Macros w 8}
    (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2) :
    ∑ es ∈ f.histories pub m choices, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ((List.range' 0 f.count).map fun i => ∑ x ∈ f.rowOptions m choices i, outcomeValue x).prod := by
  classical
  rw [histories, Finset.sum_image]
  · simp_rw [directory_weight, opt_prod]
    exact sum_rowProducts ..
  · intro x hx y hy e
    have a := (mem_rowProducts spec ..).1 hx
    have b := (mem_rowProducts spec ..).1 hy
    exact scanTrace_inj _ _ _ a.2 b.2 (a.1.trans b.1.symm) (List.append_cancel_left e)

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCommonAdvice

/-! # Joint finite table, chart and advice bounds before the live pin choice -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing MvPolynomial Branch VPVNP
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

/-- Scalar storage for the fixed tables and the advised chart rows, including
the output offset of each weighted row. One extra bit per field word allows a
positive word width. The chart index and its pinned-coordinate mask are counted
in the final summand. -/
noncomputable def chartBitBudget (u h fieldBits primeBits : ℕ) : ℕ :=
  primeBits + (u + h*(h+3)+1)*(fieldBits+1) + 2*(h+1)

private theorem field_clog_of_card {p B f : ℕ} (hf : f ≤ p^B) :
    Nat.clog 2 f ≤ Nat.clog 2 p * B := by
  apply Nat.clog_le_of_le_pow
  rw [pow_mul]
  exact hf.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) B)

/-- For all lengths and every field of a fixed characteristic, a small border
circuit yields one common finite scalar field, one nonsingular arithmetic
branch and a polynomial bound for the scalar data, before any pin is selected. -/
theorem joint_advice_of_borderApprox (q : ℕ) [CharP K q]
    (G : PaidIdentity K D m) (aux : ι → K) :
    ∃ A C : ℕ, ∀ (k s : ℕ) (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
      (F : Type u) [Field F] [CharP F q],
      BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
        ∃ (R : CommonField G aux q k s ord) (chart : AdvisedBranch R),
          chartBitBudget (Fintype.card (G.Entry ⊕ ι)) (pairedTableParameters (k+1) s)
            (Nat.clog 2 (Nat.card chart.E)) (Nat.clog 2 R.p) ≤ A*(2*(k+1)+s+2)^C := by
  obtain ⟨B,A,C,select⟩ := commonField_of_borderApprox.{u,v} q G aux
  obtain ⟨a,c,choice⟩ := uniform_paired_choice_bits
  let u := Fintype.card (G.Entry ⊕ ι)
  let prime (M : ℕ) := A*M^C
  let field (M : ℕ) := prime M * B + a*(M+1)^c
  let h (M : ℕ) := M*M + M^2*M^3
  let bound (M : ℕ) := chartBitBudget u (h M) (field M) (prime M)
  have hi := PolynomiallyBounded.id
  have hp : PolynomiallyBounded prime := (PolynomiallyBounded.const A).mul (hi.pow C)
  have hf : PolynomiallyBounded field :=
    (hp.mul (PolynomiallyBounded.const B)).add ((PolynomiallyBounded.const a).mul ((hi.add (PolynomiallyBounded.const 1)).pow c))
  have hh : PolynomiallyBounded h := (hi.mul hi).add ((hi.pow 2).mul (hi.pow 3))
  have hb : PolynomiallyBounded bound :=
    (hp.add ((((PolynomiallyBounded.const u).add (hh.mul (hh.add (PolynomiallyBounded.const 3)))).add (PolynomiallyBounded.const 1)).mul
      (hf.add (PolynomiallyBounded.const 1)))).add ((PolynomiallyBounded.const 2).mul (hh.add (PolynomiallyBounded.const 1)))
  obtain ⟨a',c',upper⟩ := hb.exists_global_bound
  refine ⟨a',c',?_⟩
  intro k s ord F _ _ hp'
  obtain ⟨R,hbase,hprime⟩ := select k s ord F hp'
  obtain ⟨chart,he⟩ := R.exists_advisedBranch
  let M := 2*(k+1)+s+1
  have h₁ : pairedTableParameters (k+1) s ≤ h M := by
    refine (pairedTableParameters_le ..).trans ?_
    have hn : k+1 ≤ M := by dsimp [M]; omega
    have h2 : 2*(k+1) ≤ M := by dsimp [M]; omega
    change M*(2*(k+1)) + (k+1)^2*M^3 ≤ M*M + M^2*M^3
    gcongr
  have h₂ : Nat.clog 2 (Nat.card chart.E) ≤ field M := by
    refine he.trans (Nat.add_le_add ?_ (choice M (k+1) s (by dsimp [M]; omega) (by dsimp [M]; omega)))
    exact (field_clog_of_card hbase).trans (Nat.mul_le_mul_right _ hprime)
  refine ⟨R,chart,?_⟩
  calc
    _ ≤ bound M := by
      dsimp only [bound, chartBitBudget, u]
      gcongr
    _ ≤ _ := upper M

variable {a b h copies width : ℕ}

/-- The common finite chart field also realizes the fixed cube table identity,
at the exact same scalar addresses used in the diagonal tally. -/
theorem AdvisedBranch.cube_tables {G : PaidIdentity K D m}
    {x : Cube.TableEntry a b h copies width → K} (hx : Cube.ValidTables x)
    {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField G x q k s ord}
    (chart : AdvisedBranch R) :
    Cube.ValidTables (fun j => algebraMap R.E₀ chart.E (R.entry (Sum.inr j))) :=
  hx.specializeWith G (algebraMap R.E₀ chart.E ∘ R.entry) chart.preserves_tables

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyRAMStage

/-! # Linked execution of the complete distributed tally stage

The only comparison with the candidate common prefix is the check of the current
team's own row. Every entry of the global output is computed from that prefix. Once
all teams pass their checks, the broadcast therefore has one possible value.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ}

/-- The encoded subtotal proposed at a given team and coordinate. -/
def claimWord (f : Frame) (xs : List (List Bool)) (i j : ℕ) : Word w :=
  word w (VPVNP.TapeWord.value (xs[j+f.dim*i]?.getD []))

/-- The directory and input words immediately before and after decoding the broadcast. -/
structure Input {w : ℕ} (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (rs : List (ℕ × ℕ)) (xs : List (List Bool)) : Prop where
  /-- All pointers and dimensions including end sentinels fit. -/
  fits : f.addressesFit w (pub 0).val
  /-- The original directory. -/
  initialFrame : f.resident pub m
  /-- The sparse record stream occupies its prescribed interval. -/
  recordsAt : DiagonalTallyScatter.RecordsAt m f.records rs
  /-- The record count agrees with the installed frame. -/
  recordCount : rs.length = f.count
  /-- Every coordinate is in the combined tally bank. -/
  coords : ∀ r ∈ rs, r.1 < f.dim
  /-- No partial sum wraps at any physical counter address. -/
  sumsFit : ∀ a, (m a).val + DiagonalTallyScatter.incrementAt f.localBase a rs < 2^w
  /-- Scatter does not overwrite its yet-unread records. -/
  separate : DiagonalTallyScatter.Separate f.localBase f.dim f.records (f.records+2*f.count)
  /-- The scalar directory remains readable after the local updates. -/
  afterLocalFrame : f.resident pub (DiagonalTallyScatter.after f.localBase rs m)
  /-- The bit stream of common, fixed-width subtotal words remains readable after scatter. -/
  bitsAt : DiagonalTallyBits.WordsAt (DiagonalTallyScatter.after f.localBase rs m) f.rawBits xs
  /-- The broadcast has one word for every team and coordinate. -/
  claimCount : xs.length = f.teams*f.dim
  /-- Every subtotal has its exact fixed binary length. -/
  wordLengths : ∀ b ∈ xs, b.length = f.width
  /-- The raw and decoded intervals do not overlap. -/
  packSeparate : f.rawBits+(f.teams*f.dim)*f.width ≤ f.claims ∨
    f.claims+f.teams*f.dim ≤ f.rawBits
  /-- The scalar directory is readable at both final subroutines. -/
  decodedFrame : f.resident pub (DiagonalTallyBits.outputMemory (DiagonalTallyScatter.after f.localBase rs m) f.claims xs)
  /-- The global output follows the decoded claim array. -/
  totalsSeparate : f.claims+f.dim*f.teams ≤ f.totals
  /-- The decoded subtotal words are separate from the local count bank. -/
  localSeparate : f.localBase+f.dim ≤ f.claims ∨ f.claims+f.teams*f.dim ≤ f.localBase

/-- The linked routine returns after the four directory reads and the sparse
update, bit decode, one row check, and all column sums. -/
def costBound (f : Frame) : ℕ :=
  scatterSetup.slots + packSetup.slots + verifySetup.slots + aggregateSetup.slots +
    (13*f.count+3) + (8*(f.teams*f.dim)*(f.width+1)+8) + (6*f.dim+1) +
    ((5*f.teams+8)*f.dim+1)

/-- Every encoded word appears at its prescribed rectangular address in the decoded memory. -/
theorem contains_claimWord (f : Frame) (xs : List (List Bool)) (m : Memory w)
    (hx : xs.length = f.teams*f.dim) :
    f.toTotalsFrame.contains (claimWord f xs) (DiagonalTallyBits.outputMemory m f.claims xs) := by
  intro i hi j hj
  have hj' : j+f.dim*i < xs.length := by
    rw [hx, Nat.mul_comm f.teams f.dim]
    have h := Nat.mul_le_mul_left f.dim (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ] at h
    omega
  rw [Nat.add_assoc, DiagonalTallyBits.outputMemory_word _ _ _ _ hj']
  simp [claimWord, List.getElem?_eq_getElem hj']

/-- The actual linked table has a positive, choice-free path for a valid assignment
and a broadcast agreeing with its own row. At the output it has written precisely the
sums of the individual decoded subtotal words. -/
theorem stage_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (rs : List (ℕ × ℕ)) (xs : List (List Bool))
    (h : Input f pub m rs xs)
    (hm : ∀ j < f.dim, DiagonalTallyScatter.after f.localBase rs m (f.localBase+j) =
      claimWord f xs f.team j) :
    let packed := DiagonalTallyBits.outputMemory (DiagonalTallyScatter.after f.localBase rs m) f.claims xs
    ∃ es t, Runs pub mac stage s m es t (writeTotals f.toTotalsFrame
        (fun j => ∑ i : Fin f.teams, claimWord f xs i.val j) packed 0 f.dim) ∧
      traceCost es ≤ costBound f ∧ ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0 := by
  let localMem := DiagonalTallyScatter.after f.localBase rs m
  let packed := DiagonalTallyBits.outputMemory localMem f.claims xs
  have hh := h.fits
  obtain ⟨dir,localFit,recordFit,rawFit,claimFit,totalFit,teamFit,teamsFit,widthFit⟩ := hh
  obtain ⟨a,s₁,r₁,c₁,loaded⟩ := scatterSetup_runs pub mac m s f h.initialFrame h.fits
  obtain ⟨b,s₂,r₂,_,_,c₂⟩ := DiagonalTallyScatter.scatter_runs pub mac s₁ m rs loaded (by rw [h.recordCount])
    localFit.le h.separate h.recordsAt h.coords h.sumsFit
  obtain ⟨c,s₃,r₃,c₃,p₅₀,p₅₁,p₅₂,p₅₃,p₆₃⟩ := packSetup_runs pub mac localMem s₂ f h.afterLocalFrame h.fits
  obtain ⟨d,s₄,r₄,c₄,_,_,_⟩ := DiagonalTallyBits.pack_runs pub mac s₃ localMem xs p₅₀ p₅₃
    (p₅₁.trans h.claimCount.symm) p₅₂ p₆₃ widthFit h.wordLengths
    (h.claimCount ▸ rawFit) (by rw [h.claimCount]; omega)
    (h.claimCount ▸ h.packSeparate) h.bitsAt
  obtain ⟨e,s₅,r₅,c₅,h₄₈,h₄₉,h₅₀,h₆₃⟩ := verifySetup_runs pub mac packed s₄ f h.decodedFrame h.fits
  have table := contains_claimWord f xs localMem h.claimCount
  have indexFit := Nat.mul_le_mul_right f.dim (Nat.succ_le_of_lt teamFit)
  rw [Nat.succ_mul] at indexFit
  obtain ⟨g,s₆,r₆,c₆,_,_,_,_⟩ := verifyRow_runs (pub := pub) (macros := mac) f.dim f.localBase
    (f.claims+f.team*f.dim) s₅ packed localFit (by omega) h₄₈ h₄₉ h₅₀ h₆₃ (by
      intro j hj
      have outside : f.localBase+j < f.claims ∨ f.claims+xs.length ≤ f.localBase+j := by
        rw [h.claimCount]
        rcases h.localSeparate with h | h <;> omega
      have he := DiagonalTallyBits.outputMemory_outside localMem f.claims (f.localBase+j) xs outside
      have hx := table f.team teamFit j hj
      exact he.trans ((hm j hj).trans (by simpa [Nat.mul_comm, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hx.symm)))
  obtain ⟨k,s₇,r₇,c₇,hf,hj⟩ := aggregateSetup_runs pub mac packed s₆ f h.decodedFrame h.fits
  obtain ⟨l,t,r₈,c₈,_,_⟩ := aggregate_runs (pub := pub) (macros := mac) f.toTotalsFrame
    ⟨by simpa [Nat.mul_comm] using claimFit,totalFit,teamsFit⟩ h.totalsSeparate
    (claimWord f xs) 0 f.dim (Nat.zero_add _) s₇ packed hf (by simpa using hj) table
  have run := r₁.seq (r₂.seq (r₃.seq (r₄.seq (r₅.seq (r₆.seq (r₇.seq r₈))))))
  refine ⟨_,t,run, ?_, ordinary_run (show ordinary stage = true by decide) run⟩
  simp only [traceCost,VPVNP.RAMBuckets.cost_append]
  change traceCost a + (traceCost b + (traceCost c + (traceCost d + (traceCost e +
    (traceCost g + (traceCost k + traceCost l)))))) ≤ _
  rw [ordinary_cost (by decide) r₂, ordinary_cost (by decide) r₄, ordinary_cost (by decide) r₆,
    ordinary_cost (by decide) r₈, c₂.1, c₄.1, c₆.1, c₈.1, h.claimCount,h.recordCount]
  have hx := DiagonalTallyBits.ticks_le (f.teams*f.dim) f.width
  unfold costBound
  omega

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankSiteView

/-! # Physical word views at the two ends of a sewn cable

Each cell supplies its internal guesses, staging bits and received words. Reading
the packed port at either end gives the corresponding site-local physical
assignment at the same cable lane.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankSite

open Crossing CellSparse Shortening.StaticRows
open scoped Classical

variable {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → C)
variable (aux : N.Site → ℕ)

/-- The three blocks of the arbitrary bit assignment in each owning cell. -/
structure CellBanks where
  /-- Internal cable bits are guessed once per cell. -/
  guessed : ∀ c, Fin (CellAddresses.guessedSize N cell c) → Bool
  /-- Auxiliary words reserved for all sites in the cell. -/
  staged : ∀ c, Fin (CellAddresses.siteSize N cell c aux) → Bool
  /-- Endpoint and exterior data supplied to the owning cell. -/
  supplied : ∀ c, Fin (CellAddresses.suppliedSize N cell c) → Bool

variable {N cell aux} (W : CellBanks N cell aux) {ne np : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)

/-- The bank queried by a sparse record at a fine site. -/
noncomputable def CellBanks.read (v : N.Site) : ℕ → Bool :=
  let c := cell v
  lookup (CellAddresses.bank N cell c aux (W.guessed c) (W.staged c) (W.supplied c))

/-- The complete assignment obtained by extending the site's local physical wire values. -/
noncomputable def CellBanks.wires (v : N.Site) : N.Assignment :=
  let c := cell v
  CellAddresses.assignment N cell c edgeID portID (W.guessed c) (W.supplied c)

variable (N cell aux)

/-- The actual cable word base at the named source or destination. -/
noncomputable def cableBase (z : N.Edge) (src : Bool) : ℕ :=
  let v := incidentSite N z src
  CellAddresses.wireBase N cell (cell v) edgeID portID aux ⟨v,rfl⟩ (incidentWire N z src)

/-- The canonical contiguous bit at either end is precisely the chosen physical
assignment. Self-loops share their one guessed cable word. -/
theorem cable_read (z : N.Edge) (src : Bool) (k : Fin (N.width z)) :
    W.read (incidentSite N z src) (cableBase N cell aux edgeID portID z src+k.val) =
      W.wires edgeID portID (incidentSite N z src) z k := by
  let v := incidentSite N z src
  exact CellAddresses.assignment_at N cell (cell v) edgeID portID aux (W.guessed _) (W.staged _) (W.supplied _)
    ⟨v,rfl⟩ (incidentWire N z src) k

end Packing.BankSite

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISABroadcastProof

/-! # Complete native common-broadcast test

The branch is read on a physical incident block. Every other incident
block must carry the same prefix. The returned contiguous scratch words
are exactly the bits on the chosen reference block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- All physical incident prefixes equal the reference prefix. -/
def BroadcastFrame.Agrees (f : BroadcastFrame) (mem : ℕ → ℕ) : Prop :=
  ∀ v < f.teams, v ≠ f.team → ∀ j < f.header, mem (f.addr v j) = mem (f.addr f.partner j)

/-- Allowance for setup, the one reference copy, and all incident comparisons. -/
def BroadcastFrame.readTicks (f : BroadcastFrame) : ℕ :=
  headerSetup.slots + ((2+f.header*(copyHeaderBit.slots+1)) +
    (2+f.teams*(6+f.header*(compareHeaderBit.slots+1))))

private theorem copy_agrees_iff {w : ℕ} (f : BroadcastFrame) {base : ℕ}
    (fit : f.Fits w base) (m : ℕ → ℕ) (mt : Memory w)
    (image : readings mt = f.copied m f.header) :
    (∀ v < f.teams, v ≠ f.team → ∀ j < f.header, mt (f.addr v j) = mt (f.dst+j)) ↔ f.Agrees m := by
  have eq (v : ℕ) (hv : v < f.teams) (hd : v ≠ f.team) (j : ℕ) (hj : j < f.header) :
      mt (f.addr v j) = mt (f.dst+j) ↔ m (f.addr v j) = m (f.addr f.partner j) := by
    have before : f.addr v j < f.dst :=
      (f.addr_lt_input fit hv hd (hj.trans_le fit.cap)).trans_le
        (fit.input.trans (by have := fit.frame; omega))
    rw [←Fin.val_inj]
    change readings mt (f.addr v j) = readings mt (f.dst+j) ↔ _
    rw [image, f.copied_before m f.header _ before, f.copied_at m hj]
  exact ⟨fun h v hv hd j hj ↦ (eq v hv hd j hj).mp (h v hv hd j hj),
    fun h v hv hd j hj ↦ (eq v hv hd j hj).mpr (h v hv hd j hj)⟩

/-- On actual Boolean input words, the native broadcast checker returns exactly
when the physical prefixes agree. Its returned scratch memory contains the
reference prefix and preserves all words outside that interval. -/
theorem readBroadcast_test {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (bits : f.ReferenceBits (readings m)) :
    TestRun pub macros readBroadcast s m f.readTicks (f.Agrees (readings m))
      (fun z ↦ f.Stable z.reg ∧ z.mem = f.copied (readings m) f.header) := by
  obtain ⟨es,t,first,cost,stable⟩ := headerSetup_run f pub macros s m image fit
  have setup : BoundedRun pub macros headerSetup s m headerSetup.slots
      (fun z ↦ f.Stable z.reg ∧ z.mem = readings m) := ⟨es,t,m,first,cost,stable,rfl⟩
  let P (z : NatState) := f.Stable z.reg ∧ z.mem = f.copied (readings m) f.header
  have compare (u : Bank w) (mu : Memory w) (hp : P (.ofWords u mu)) :
      TestRun pub macros compareHeaders u mu (2+f.teams*(6+f.header*(compareHeaderBit.slots+1)))
        (f.Agrees (readings m)) P := by
    obtain ⟨st,hm⟩ := hp
    change readings mu = f.copied (readings m) f.header at hm
    have img : f.At (readings pub) (readings mu) := hm ▸ f.copied_image fit image _
    have same := copy_agrees_iff f fit (readings m) mu hm
    constructor
    · intro h
      obtain ⟨fs,z,run,cap,kept,_⟩ := compareHeaders_run f img fit st (same.mpr h) (macros := macros)
      exact ⟨fs,z,mu,run,cap,kept,hm⟩
    · intro fs z mz run
      obtain ⟨rfl,st',_,agree⟩ := compareHeaders_sound f img fit st run
      exact ⟨same.mp agree,st',hm⟩
  have tail (u : Bank w) (mu : Memory w) (hp : f.Stable (readings u) ∧ readings mu = readings m) :
      TestRun pub macros (.seq copyHeader compareHeaders) u mu
        ((2+f.header*(copyHeaderBit.slots+1))+(2+f.teams*(6+f.header*(compareHeaderBit.slots+1))))
        (True ∧ f.Agrees (readings m)) P := by
    obtain ⟨st,hm⟩ := hp
    have same : mu = m := funext fun j ↦ Fin.ext (congrFun hm j)
    subst mu
    exact ((copyHeader_run f pub macros u m image fit bits st).asTest (by decide)).seq compare
  exact ((setup.asTest (by decide)).seq tail).mono le_rfl (by simp) (fun _ h ↦ h)

end RoutingISA

end BorderVNP
end Computability
end OAI

end
