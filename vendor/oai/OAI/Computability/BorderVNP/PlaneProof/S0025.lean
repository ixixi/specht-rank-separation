module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0012
public import OAI.Computability.VPVNP.RAMTapeRecordBuffer
public import OAI.Computability.VPVNP.RAMTapeWordOperands
public import OAI.Computability.VPVNP.RAMTapeUnaryWordValue
public import OAI.Computability.VPVNP.RAMTapeRoutinePorts
public import OAI.Computability.VPVNP.RAMTapeWordSlice
public import OAI.Computability.VPVNP.RAMTapeCoefficient
public import Mathlib.Order.Filter.AtTopBot.Basic
public import OAI.Computability.BorderVNP.PlaneProof.S0001
public import OAI.Computability.BorderVNP.PlaneProof.S0000
public import Mathlib.Data.List.FinRange
public import OAI.Computability.BorderVNP.PlaneProof.S0013
public import OAI.Computability.VPVNP.RAMTapeSitePostClock
public import OAI.Computability.VPVNP.RAMTapeRoutineTotalPorts
public import OAI.Computability.VPVNP.EvaluatorRoutineFrame

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalAdmissibleRange

/-! # Intersecting processor bounds before the two stretch exponents are chosen -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter

/-- A single processor-length threshold covers every batch in the stated range. -/
def AdmissibleRange (ω : ℝ) (p : ℕ → ℕ → Prop) :=
  ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → p n r

/-- Shrinking the batch exponent preserves all the uniform estimates. -/
theorem AdmissibleRange.shrink {p : ℕ → ℕ → Prop} {u v : ℝ}
    (h : AdmissibleRange v p) (huv : u ≤ v) : AdmissibleRange u p := by
  filter_upwards [h,eventually_ge_atTop 1] with n hn one
  intro r hr room
  exact hn r hr (room.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one : (1:ℝ) ≤ n) huv)))

theorem stretch_one (ρ : ℝ) (n : ℕ) : 1 ≤ stretch ρ n :=
  Nat.le_floor (show ((1:ℕ):ℝ) ≤ (2:ℝ)^((n:ℝ)^ρ) from
    by simpa using Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Evaluate a previously chosen length window at the actual rounded team size. -/
theorem AdmissibleRange.stretched {p : ℕ → ℕ → Prop} {ω ρ : ℝ}
    (h : AdmissibleRange ω p) (inside : ρ ≤ ω) :
    ∀ᶠ n : ℕ in atTop, p n (stretch ρ n) := by
  filter_upwards [h.shrink inside] with n hn
  exact hn _ (stretch_one ..) (Nat.floor_le (by positivity))

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamTapeInputEmitWord

/-! # Word staging for consecutive time-zero team records

The finite word scanner restores its source and overwrites its destination. Copy, increment,
fixed literals and a left shift with a specified low bit suffice to form the five words of
a read or write half and advance the current address. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit

open VPVNP BurstRAM RAMTape TapeWord

/-- The unread input, the running address, and the physical record buffer. -/
inductive Port where
  | bits | cursor | buffer (p : RecordBuffer.Port)
  deriving DecidableEq, Fintype

/-- A staging scan copies the cursor to a field, or advances it from the last address field. -/
inductive Move where
  | stage (j : Fin 5) | advance

/-- Source of the scan. -/
def Move.src : Move → Port
  | .stage _ => .cursor
  | .advance => .buffer (.field 1)

/-- Destination overwritten by the scan. -/
def Move.dst : Move → Port
  | .stage j => .buffer (.field j)
  | .advance => .cursor

private def ports (m : Move) : ScanPort → Port
  | .left => m.src
  | .right => .buffer .temp
  | .tmp => .buffer .output
  | .out => m.dst

private theorem ports_inj (m : Move) : Function.Injective (ports m) := by
  intro i j h
  cases m <;> cases i <;> cases j <;> simp_all [ports, Move.src, Move.dst]

/-- Word transformations in the two initialization records and the address counter. -/
inductive Op where
  | copy | literal (n : ℕ) | double (phase : Bool) | increment

/-- Numeric interpretation; taking the word residue implements fixed-width arithmetic. -/
def Op.eval (op : Op) (a : ℕ) : ℕ :=
  match op with
  | .copy => a
  | .literal n => n
  | .double p => 2*a+p.toNat
  | .increment => a+1

private def normal {A : Type} : Operand.State A → Bool
  | .done _ => true
  | _ => false

private def scan {A : Type} [Fintype A] (m : Move) (step : A → Bool → Bool × A) (a : A) :=
  FiniteRoutine.ofStackCode (Operand.code step) (ports m) (.clear a) normal

private theorem scan_runs {A : Type} [Fintype A] (m : Move) (step : A → Bool → Bool × A)
    (a final : A) (s : Stacks Port) (z : List Bool) {t : ℕ}
    (ht : s (.buffer .temp) = []) (ho : s (.buffer .output) = [])
    (h : StackRuns (Operand.code step) t (.clear a) (scanStacks (s m.src) [] [] (s m.dst))
      (.done final) (scanStacks (s m.src) [] [] z)) :
    (scan m step a).Runs t s (Function.update s m.dst z) := by
  apply FiniteRoutine.runs_ofStackCode_framed (ports_inj m) (normal := normal) rfl
    (exit := .done final) rfl (fun q hn => by cases q <;> first | rfl | contradiction) h
  · intro i; cases i <;> first | rfl | exact ht | exact ho
  · intro i
    cases m <;> cases i <;> simp [ports, Move.dst, Move.src, scanStacks, ht, ho]
  · intro k hk; exact Function.update_of_ne (Ne.symm (hk .out)) ..

private def delay (prev b : Bool) := (prev, b)
private def inc (carry b : Bool) := (b ^^ carry, b && carry)

private theorem delay_spec (p : Bool) (xs : List Bool) :
    (Operand.emitted delay p xs).1.length = xs.length ∧
    value (Operand.emitted delay p xs).1 + 2^xs.length * (Operand.emitted delay p xs).2.toNat =
      p.toNat + 2*value xs := by
  induction xs generalizing p with
  | nil => simp [Operand.emitted, value]
  | cons b xs ih =>
    obtain ⟨hl, hv⟩ := ih b
    simp only [Operand.emitted, delay, List.length_cons, hl, value, pow_succ]
    constructor
    · trivial
    · rw [show 2^xs.length*2*(Operand.emitted delay b xs).2.toNat =
          2*(2^xs.length*(Operand.emitted delay b xs).2.toNat) by ring]
      omega

private theorem inc_emitted (p : Bool) (xs : List Bool) :
    Operand.emitted inc p xs = UnaryWord.incScan p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons b xs ih => simp [Operand.emitted, UnaryWord.incScan, inc, ih]

/-- Fixed named-stack word table. Its number of control states depends only on the operation. -/
def load (m : Move) : Op → FiniteRoutine Port
  | .copy => scan m Operand.copyBit ()
  | .literal n => scan m (Operand.literalBit n) (Fin.last n)
  | .double p => scan m delay p
  | .increment => scan m inc true

/-- The word scanner performs one pass in each direction and clears the old destination. -/
theorem load_runs {w : ℕ} (m : Move) (op : Op) (s : Stacks Port) (a : Word w)
    (hs : s m.src = wordBits a) (ht : s (.buffer .temp) = []) (ho : s (.buffer .output) = []) :
    (load m op).Runs ((s m.dst).length + 7*w+3) s
      (Function.update s m.dst (wordBits (Fin.ofNat (2^w) (op.eval a.val)))) := by
  let xs := wordBits a
  have len : xs.length = w := length_wordBits _
  cases op with
  | copy =>
    have ha : Fin.ofNat (2^w) a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    rw [Op.eval, ha]
    apply scan_runs m _ _ () _ _ ht ho
    simpa only [hs, length_wordBits] using Operand.copy_run (wordBits a) (s m.dst)
  | literal n =>
    obtain ⟨z, hr⟩ := Operand.literal_run n a (s m.dst)
    apply scan_runs m _ _ z _ _ ht ho
    simpa only [hs, Op.eval] using hr
  | double p =>
    obtain ⟨hl, hv⟩ := delay_spec p xs
    let z := Operand.emitted delay p xs
    have hlo := value_lt z.1
    rw [show z.1.length = w from hl.trans len] at hlo
    have he : z.1 = wordBits (Fin.ofNat (2^w) (2*a.val+p.toNat)) := by
      apply eq_of_length_value (by simp only [length_wordBits]; exact hl.trans len)
      rw [value_wordBits, Fin.val_ofNat, Nat.add_comm]
      rw [← Nat.mod_eq_of_lt hlo]
      have hmod := congrArg (· % (2^w)) hv
      simpa only [len, Nat.add_mul_mod_self_left, xs, value_wordBits] using hmod
    apply scan_runs m _ _ z.2 _ _ ht ho
    simpa only [hs, xs, length_wordBits, Op.eval, ← he] using Operand.run delay p xs (s m.dst)
  | increment =>
    let z := UnaryWord.incScan true xs
    have hl : z.1.length = w := (UnaryWord.incScan_length ..).trans len
    have hlo := value_lt z.1
    rw [hl] at hlo
    have he : z.1 = wordBits (Fin.ofNat (2^w) (a.val+1)) := by
      apply eq_of_length_value (by simp only [length_wordBits]; exact hl)
      rw [← Nat.mod_eq_of_lt hlo]
      have hmod := congrArg (· % (2^w)) (UnaryWord.incScan_value true xs)
      simpa only [len, Nat.add_mul_mod_self_left, xs, value_wordBits,
        Bool.toNat_true, Fin.val_ofNat] using hmod
    apply scan_runs m _ _ z.2 _ _ ht ho
    simpa only [hs, inc_emitted, xs, length_wordBits, Op.eval, ← he] using Operand.run inc true xs (s m.dst)

end TeamTapeInputEmit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamProbeWordCast

/-!
# Extending logical probe words to physical sorting words

The phase bit used to distinguish the two records of a probe requires one more
address bit. Zero-extending the payload and access words to this physical
width preserves every step of the logical memory execution.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamProbeEmit

open VPVNP BurstRAM TeamRecords

variable {w : ℕ}

/-- Extend a little-endian logical word by one zero high bit. -/
def widen (a : Word w) : Word (w + 1) :=
  ⟨a.val, a.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ w))⟩

/-- The enlarged word has exactly the old bits followed by a zero. -/
theorem wordBits_widen (a : Word w) : wordBits (widen a) = wordBits a ++ [false] := by
  apply TapeWord.eq_of_length_value
  · simp
  · simp [TapeWord.value_append, TapeWord.value_wordBits, TapeWord.value, widen]

/-- Widening preserves distinct word values. -/
theorem widen.injective : Function.Injective (widen (w := w)) :=
  fun _ _ h => Fin.ext (congrArg (fun a : Word (w + 1) => a.val) h)

/-- Change only the payload width of a four-word probe record. -/
def widenRecord (r : Record (Word w)) : Record (Word (w + 1)) :=
  ⟨r.address, r.tick, widen r.before, widen r.after⟩

/-- Zero-extend the optional write of an access. A read stays a read. -/
def widenAccess (e : Access (Word w)) : Access (Word (w + 1)) :=
  ⟨e.address, e.tick, e.write.map widen⟩

/-- Bounded logical addresses and ticks fit the physical pair, including its phase bit. -/
theorem probeFits_widenRecord (r : Record (Word w)) (ha : r.address < 2^w)
    (ht : r.tick < 2^w) : TeamTapeSorting.ProbeFits (widenRecord r) :=
  ⟨TeamTapeSorting.doubledAddress_fits ha,
   ht.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ w))⟩

private theorem widen_record (e : Access (Word w)) (a : Word w) :
    widenRecord (e.record a) = (widenAccess e).record (widen a) := by
  rcases e with ⟨_, _, write⟩
  cases write <;> rfl

/-- Widening all records agrees with executing the widened accesses from widened memory. -/
theorem widen_transcript (m : ℕ → Word w) (es : List (Access (Word w))) :
    (transcript m es).map widenRecord = transcript (widen ∘ m) (es.map widenAccess) := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, transcript, ih, widen_record, Function.comp_apply]
    congr 2
    rw [Function.comp_update]
    change Function.update (widen ∘ m) e.address (widen (e.record (m e.address)).after) =
      Function.update (widen ∘ m) e.address ((widenAccess e).record (widen (m e.address))).after
    rw [← widen_record]
    rfl

/-- All four fields of the original record are recovered uniquely from the widened record. -/
theorem widenRecord_injective : Function.Injective (widenRecord (w := w)) := by
  rintro ⟨a, t, b, c⟩ ⟨a', t', b', c'⟩ h
  obtain ⟨rfl, rfl, hb, hc⟩ := Record.mk.inj h
  obtain rfl := widen.injective hb
  obtain rfl := widen.injective hc
  rfl

/-- Widening the path and its guesses preserves the local instruction checks on every probe. -/
theorem matches_widen {es : List (Access (Word w))} {rs : List (Record (Word w))}
    (h : Matches es rs) : Matches (es.map widenAccess) (rs.map widenRecord) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    refine .cons ?_ ih
    exact (congrArg widenRecord h).trans (widen_record _ _)

/-- Access extension preserves the entire sequence of timestamp-address keys. -/
theorem timed_widen_iff (es : List (Access (Word w))) :
    Timed (es.map widenAccess) ↔ Timed es := by
  simp only [Timed, List.map_map]
  rfl

/-- From initially zero memory, validity of a full probe transcript is reflected by extension. -/
theorem widen_transcript_iff (rs : List (Record (Word w))) (es : List (Access (Word w))) :
    rs.map widenRecord = transcript (fun _ => 0) (es.map widenAccess) ↔
      rs = transcript (fun _ => 0) es := by
  have hzero : widen ∘ (fun _ : ℕ => (0 : Word w)) = fun _ => 0 := rfl
  rw [← hzero, ← widen_transcript]
  exact (List.map_injective_iff.mpr widenRecord_injective).eq_iff

end TeamProbeEmit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSignedStack

/-! # Realizing signed finite-stack validators inside the universal processor

The signed path count of a fixed stack machine is realized by a single literal two-tape
program. A halt in a designated negative state writes the sign symbol. The quadratic physical
overhead is explicit, so the `n^25` private calls and polynomial local work of Lemma 7.1
fit the signed universal clock whenever their elementary stack steps meet its local bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamStack

open VPVNP.RAMTape VPVNP.UniversalMachine StackCompiler Filter

variable {k : ℕ} {Q : Type*}

/-- Signed leaves of a stack program. A control label fixes the sign on an accepting halt. -/
def paths {K : Type*} [DecidableEq K] (code : StackCode K Q) (neg : Q → Bool) : ℕ → Q → Stacks K → ℤ
  | 0, _, _ => 0
  | n + 1, q, s => match code q with
    | .push i b r => paths code neg n r (Function.update s i (b :: s i))
    | .pop i f => paths code neg n (f (s i).head?) (Function.update s i (s i).tail)
    | .goto r => paths code neg n r s
    | .choose low high => paths code neg n low s + paths code neg n high s
    | .halt accept => TeamTape.haltWeight accept (neg q)

/-- Only ready phases of the stack interpreter can reach a halt instruction. -/
def phaseNegative (neg : Q → Bool) : Phase k Q → Bool
  | .ready q => neg q
  | _ => false

variable [Fintype Q]

/-- The actual signed two-tape table for a finite stack machine. -/
noncomputable abbrev machine (code : StackCode (Fin k) Q) (neg : Q → Bool) (start : Q) : Program :=
  TeamTape.table (.ready start) (rows code) (phaseNegative neg)

private noncomputable abbrev physical (code : StackCode (Fin k) Q) (neg : Q → Bool) (start : Q)
    (ticks : ℕ) (q : Q) (s : Stacks (Fin k)) : ℤ :=
  TeamTape.value (.ready start) (rows code) (phaseNegative neg) ticks (.ready q)
    (tapeList (packed s)) (tapeList [])

private theorem physical_step (code : StackCode (Fin k) Q) (neg : Q → Bool) (start : Q)
    {t B ticks : ℕ} {q s r s'} (step : StackStep code q s r s') (size : (packed s).length+t+1 ≤ B)
    (clock : (t+1)*(6*B+4) ≤ ticks)
    (ih : ∀ left, (packed s').length+t ≤ B → t*(6*B+4) ≤ left →
      physical code neg start left r s' = paths code neg t r s') :
    physical code neg start ticks q s = paths code neg t r s' := by
  obtain ⟨d, hd, run⟩ := step_run code step
  have grow := step_size code step
  have bound : d ≤ 6*B+4 := by omega
  rw [Nat.succ_mul] at clock
  have he : ticks - d + d = ticks := by omega
  have hr := TeamTape.runs_value run (.ready start) (phaseNegative neg) (ticks-d)
  rw [he] at hr
  exact hr.trans (ih _ (by omega) (by omega))

/-- Every elementary stack path has its signed weight in the compiled machine, with the
same quadratic tape overhead as the unsigned compiler. -/
theorem physical_eq (code : StackCode (Fin k) Q) (neg : Q → Bool) (start : Q)
    (t : ℕ) (q : Q) (s : Stacks (Fin k)) (B ticks : ℕ)
    (stops : StopsWithin code t q s) (size : (packed s).length+t ≤ B) (clock : t*(6*B+4) ≤ ticks) :
    TeamTape.value (.ready start) (rows code) (phaseNegative neg) ticks (.ready q)
      (tapeList (packed s)) (tapeList []) = paths code neg t q s := by
  induction t generalizing q s ticks with
  | zero => exact stops.elim
  | succ t ih =>
    cases h : code q with
    | push i b r =>
      simp only [StopsWithin, h] at stops
      simp only [paths, h]
      exact physical_step code neg start (.push h) (by omega) clock (fun _ => ih _ _ _ stops)
    | pop i f =>
      simp only [StopsWithin, h] at stops
      simp only [paths, h]
      exact physical_step code neg start (.pop h) (by omega) clock (fun _ => ih _ _ _ stops)
    | goto r =>
      simp only [StopsWithin, h] at stops
      simp only [paths, h]
      exact physical_step code neg start (.goto h) (by omega) clock (fun _ => ih _ _ _ stops)
    | choose low high =>
      simp only [StopsWithin, h] at stops
      rw [Nat.succ_mul] at clock
      obtain ⟨ticks, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
      rw [TeamTape.value_step]
      simp only [rows, h, TeamTape.after, update_stay, paths]
      exact congrArg₂ Int.add (ih low s ticks stops.1 (by omega) (by omega))
        (ih high s ticks stops.2 (by omega) (by omega))
    | halt b =>
      rw [Nat.succ_mul] at clock
      obtain ⟨ticks, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
      rw [TeamTape.value_step]
      simp only [rows, h, TeamTape.after, phaseNegative, paths]

/-- On its own prefix and arbitrary payload the signed table contributes exactly its signed
stack path sum to the coefficient in (2.1). -/
theorem prefix_value (code : StackCode (Fin (k+1)) Q) (neg : Q → Bool) (start : Q)
    (payload : Word) (T : ℕ) :
    let P := machine code neg start
    let raw := programPrefix P ++ payload
    StopsWithin code T start (inputStacks raw) →
    T * (6 * (raw.length + (k+1) + T) + 4) ≤ raw.length^100 →
    signedCount raw.get = paths code neg T start (inputStacks raw) := by
  intro P raw stops clock
  simp only [signedCount, List.ofFn_get, raw, decode_programPrefix]
  change signedPaths P (raw.length^100) (initial (program code start) raw) = _
  rw [physical_initial]
  exact physical_eq code neg start T start (inputStacks raw) (raw.length+(k+1)+T) _ stops
    (by simp [packed_input]) clock

/-- The published local bound allows `n` private routines of `O(n^25)` elementary steps
and `O(n²)` record operations of `O(n⁴)` steps. Even after physical compilation, a single
length threshold for the fixed program puts every such path inside `n^100`. -/
theorem eventually_physical_clock (c ports : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ T : ℕ, T ≤ c * (n * n^25 + n^2 * n^4) →
      T * (6 * (n + ports + T) + 4) ≤ n^100 := by
  filter_upwards [eventually_ge_atTop (max 28 (max (2*c) ports))] with n hn
  have hn28 := (le_max_left ..).trans hn
  have hco := (le_max_left ..).trans ((le_max_right ..).trans hn)
  have hp := (le_max_right ..).trans ((le_max_right ..).trans hn)
  have hn1 : 1 ≤ n := by omega
  have hn27 : n ≤ n^27 := Nat.le_self_pow (by decide) _
  have six : n^6 ≤ n^26 := Nat.pow_le_pow_right hn1 (by decide)
  intro T hT
  rw [← Nat.pow_succ', ← pow_add] at hT
  have hb : T ≤ n^27 := calc
    _ ≤ c * (n^26 + n^26) := hT.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left six _))
    _ = (2*c)*n^26 := by ring
    _ ≤ n*n^26 := Nat.mul_le_mul_right _ hco
    _ = n^27 := (Nat.pow_succ' ..).symm
  calc
    _ ≤ n^27 * (28*n^27) := Nat.mul_le_mul hb (by omega)
    _ = 28 * n^54 := by ring
    _ ≤ n * n^54 := Nat.mul_le_mul_right _ hn28
    _ = n^55 := (Nat.pow_succ' ..).symm
    _ ≤ n^100 := Nat.pow_le_pow_right hn1 (by decide)

end TeamStack

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamTranscript

/-!
# Weighted RAM histories in processor teams

In §7.2 of *An explicit VNP family requires superpolynomial border circuit size
over every field*, an ordinary instruction can access at most one word and a
local subroutine can read a consecutive interval. Fixing a path fixes these
operations, their private choices and their weights. The greedy processor
boundaries, guessed words and physical sorting messages are then uniquely
recoverable from their local checks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTranscript

open Filter VPVNP

/-- Memory action specified by a path at one instruction. Ordinary instructions can
omit the probe, read its address, or write a new value. A subroutine reads a burst. -/
inductive Action (Word : Type*) where
  | ordinary (probe : Option (ℕ × Option Word))
  | burst (start length : ℕ)

variable {Word A : Type*}

/-- Extra ticks charged for subroutine input. -/
def Action.extra : Action Word → ℕ
  | .ordinary _ => 0
  | .burst _ q => q

/-- Records emitted by an instruction starting at a given tick. -/
def Action.accesses (t : ℕ) : Action Word → List (TeamRecords.Access Word)
  | .ordinary none => []
  | .ordinary (some (a, v)) => [⟨a, t, v⟩]
  | .burst a q => TeamRecords.readBurst a t q

private theorem burst_bounds (a t q : ℕ) :
    let es := TeamRecords.readBurst (Word := Word) a t q
    es.length = q ∧ es.Pairwise (fun e f => e.tick < f.tick) ∧
      ∀ e ∈ es, t ≤ e.tick ∧ e.tick < t + q := by
  induction q generalizing a t with
  | zero => simp [TeamRecords.readBurst]
  | succ q ih =>
    obtain ⟨hlen, hp, hb⟩ := ih (a + 1) (t + 1)
    simp only [TeamRecords.readBurst, List.length_cons, hlen, List.pairwise_cons, true_and]
    refine ⟨⟨fun e he => (hb e he).1, hp⟩, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · simp
    · have := hb e he; omega

private theorem action_bounds (t : ℕ) (x : Action Word) :
    (x.accesses t).length ≤ 1 + x.extra ∧
    (x.accesses t).Pairwise (fun e f => e.tick < f.tick) ∧
    ∀ e ∈ x.accesses t, t ≤ e.tick ∧ e.tick < t + (1 + x.extra) := by
  cases x with
  | ordinary p =>
    cases p with
    | none => simp [Action.accesses, Action.extra]
    | some p => obtain ⟨a, v⟩ := p; simp [Action.accesses, Action.extra]
  | burst a q =>
    obtain ⟨hlen, hp, hb⟩ := burst_bounds (Word := Word) a t q
    refine ⟨by simp [Action.accesses, Action.extra, hlen], hp, ?_⟩
    intro e he
    have ⟨hlo, hhi⟩ := hb e he
    exact ⟨hlo, by simp only [Action.extra]; omega⟩

/-- Chronological probes of a path, with the actual one-plus-burst tick charges. -/
def probes (action : A → Action Word) : ℕ → List A → List (TeamRecords.Access Word)
  | _, [] => []
  | t, x :: xs => (action x).accesses t ++ probes action (t + (1 + (action x).extra)) xs

/-- A path produces at most one record per charged tick. Its occupied slots are
strictly increasing in time, including when consecutive instructions share an address. -/
theorem probes_spec (action : A → Action Word) (t : ℕ) (xs : List A) :
    let es := probes action t xs
    es.length ≤ RAMBuckets.cost (fun x => (action x).extra) xs ∧
      es.Pairwise (fun e f => e.tick < f.tick) ∧ ∀ e ∈ es, t ≤ e.tick := by
  induction xs generalizing t with
  | nil => simp [probes, RAMBuckets.cost]
  | cons x xs ih =>
    have ⟨hlen, horder, htime⟩ := action_bounds t (action x)
    have ⟨hrest, horder', htime'⟩ := ih (t + (1 + (action x).extra))
    simp only [probes, List.length_append, RAMBuckets.cost, List.pairwise_append]
    refine ⟨Nat.add_le_add hlen hrest, ⟨horder, horder', fun e he f hf =>
      (htime e he).2.trans_le (htime' f hf)⟩, ?_⟩
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (htime e he).1
    · exact (Nat.le_add_right ..).trans (htime' _ he)

/-- All prescribed inputs are written at time zero. Logical instructions start at one. -/
def accesses (action : A → Action Word) (S : ℕ) (header : ℕ → Word) (xs : List A) :
    List (TeamRecords.Access Word) := TeamRecords.initialization S header ++ probes action 1 xs

/-- The chronology required by the adjacent-record test follows from the path clock. -/
theorem accesses_timed (action : A → Action Word) (S : ℕ) (header : ℕ → Word) (xs : List A) :
    TeamRecords.Timed (accesses action S header xs) := by
  have ⟨_, ho, hpos⟩ := probes_spec action 1 xs
  apply TeamRecords.timed_initialization _ hpos
  exact List.pairwise_map.mpr (ho.imp fun h => Prod.Lex.toLex_lt_toLex.mpr (Or.inl h))

/-- For all sufficiently large lengths the processor boundary tests uniquely split
every admissible path, uniformly over positive team sizes. -/
theorem eventually_unique_blocks {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3 / 2)
    (action : A → Action Word) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r → ∀ xs : List A,
      (∀ x ∈ xs, (action x).extra ≤ TeamScales.width n (1 / 2)) →
      RAMBuckets.cost (fun x => (action x).extra) xs ≤ TeamScales.ticks ξ r n →
      ∃! bs : List (List A), bs.length = r ∧ bs.flatten = xs ∧
        Team.ValidBlocks (fun x => (action x).extra) (TeamScales.block ξ n) bs := by
  filter_upwards [TeamScales.eventually_ticks_fit hξ hξ'] with n hcap
  intro r hr xs bounded ht
  exact Team.existsUnique_teamBlocks _ _ _ _ _ bounded (ht.trans (hcap _ hr).le)

/-- At most three blocks of initialization plus one block of genuine instruction records
suffice for the initial sorting array. -/
theorem accesses_length_le {ξ : ℝ} {r n S : ℕ} (action : A → Action Word) (header : ℕ → Word)
    (xs : List A) (hi : S ≤ r * (3 * TeamScales.block ξ n))
    (ht : RAMBuckets.cost (fun x => (action x).extra) xs ≤ r * TeamScales.block ξ n) :
    (accesses action S header xs).length ≤
      2 ^ (Nat.clog 2 (4 * TeamScales.block ξ n) + Nat.clog 2 r) := by
  have hp := (probes_spec action 1 xs).1
  rw [accesses, List.length_append, TeamRecords.initialization, List.length_map, List.length_range]
  calc
    _ ≤ r * (3 * TeamScales.block ξ n) + r * TeamScales.block ξ n := Nat.add_le_add hi (hp.trans ht)
    _ = (4 * TeamScales.block ξ n) * r := by ring
    _ ≤ 2 ^ Nat.clog 2 (4 * TeamScales.block ξ n) * 2 ^ Nat.clog 2 r :=
      Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)
    _ = _ := (Nat.pow_add ..).symm


private def padded (rs : List (TeamRecords.Record Word)) (N : ℕ) : List (TeamRecords.Slot Word) :=
  rs.map (fun r => ⟨some r⟩) ++ List.replicate (N - rs.length) ⟨none⟩

/-- A placement of the chronological records into physical input slots. The permutation
allows local initialization and execution records to occupy consecutive slots at their owner. -/
def slotInput {b : ℕ} (place : Equiv.Perm (Fin (2 ^ b))) (rs : List (TeamRecords.Record Word))
    (i : ℕ) : TeamRecords.Slot Word :=
  if hi : i < 2 ^ b then ((padded rs (2 ^ b))[(place ⟨i, hi⟩).val]?).getD ⟨none⟩ else ⟨none⟩

private theorem slotInput_perm {b : ℕ} (place : Equiv.Perm (Fin (2 ^ b)))
    (rs : List (TeamRecords.Record Word)) (hfit : rs.length ≤ 2 ^ b) :
    rs.Perm ((List.ofFn (RAMSort.block b 0 (slotInput place rs))).filterMap TeamRecords.Slot.record) := by
  let p := padded rs (2 ^ b)
  have hlen : p.length = 2 ^ b := by simp [p, padded, Nat.add_sub_cancel' hfit]
  let f (i : Fin (2 ^ b)) := p[i.val]'(by rw [hlen]; exact i.isLt)
  have hf : List.ofFn f = p := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hj; simp [f]
  have hblock : RAMSort.block b 0 (slotInput place rs) = f ∘ place := by
    funext i
    have hpos : (place i).val < p.length := by rw [hlen]; exact (place i).isLt
    simp [RAMSort.block, slotInput, i.isLt, f, p, List.getElem?_eq_getElem (l := p) hpos]
  rw [hblock]
  have hp := ((place.ofFn_comp_perm f).symm).filterMap TeamRecords.Slot.record
  simpa only [hf, p, padded, List.filterMap_append, List.filterMap_map,
    Function.comp_def, List.filterMap_some, List.filterMap_replicate, List.append_nil] using hp

/-- A typed history records all processor chunks, the four-word chronological
transcript, and the actual cross-block messages of the Batcher network. -/
structure History (A Word : Type*) (r h : ℕ) where
  /-- Instructions and their chosen private data at each processor. -/
  chunks : List (List A)
  /-- Chronological records, including time-zero initialization. -/
  records : List (TeamRecords.Record Word)
  /-- Data sent by a block on each cross-block comparison layer. -/
  sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → RAMSort.Wires h (TeamRecords.Slot Word)
  /-- Record sent across each boundary between two adjacent sorted blocks. -/
  boundary : TeamSorting.Boundary (2 ^ Nat.clog 2 r) Word

/-- The local replays test their own adjacent words and the predecessor record on
each incoming boundary. The outgoing value is the final record of the local block. -/
def History.Boundaries [LinearOrder Word] [Zero Word] {r h : ℕ} (t : History A Word r h)
    (hr : 0 < r) (place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r)))) : Prop :=
  ∀ j, ∀ v : TeamSorting.Owned hr j, TeamSorting.BoundaryAt (Nat.two_pow_pos h) t.boundary v.val
    (RAMSort.replay v.val _ (RAMSort.physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) _ t.sends)
      (RAMSort.block h v.val.val (slotInput place t.records)))

/-- The processor stop rule, local instruction fields, cross-block sends and neighboring
word comparisons that must pass for the path `xs`. -/
def History.Valid [LinearOrder Word] [Zero Word] {r h : ℕ} (t : History A Word r h)
    (hr : 0 < r) (H : ℕ) (action : A → Action Word) (S : ℕ) (header : ℕ → Word)
    (place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r)))) (xs : List A) : Prop :=
  t.chunks.length = r ∧ t.chunks.flatten = xs ∧ Team.ValidBlocks (fun x => (action x).extra) H t.chunks ∧
  TeamRecords.Matches (accesses action S header xs) t.records ∧
  (∀ j, TeamSorting.ChecksAt hr t.sends (slotInput place t.records) j) ∧
  t.Boundaries hr place

/-- Product of the path weights recorded locally by the processors, in processor order. -/
def History.weight {M : Type*} [Monoid M] {r h : ℕ} (t : History A Word r h) (w : A → M) : M :=
  (t.chunks.map fun chunk => (chunk.map w).prod).prod

/-- All local multiplications retain the weight of the global chronological path. -/
theorem History.Valid.weight_eq {M : Type*} [Monoid M] [LinearOrder Word] [Zero Word] {r h H S : ℕ}
    {t : History A Word r h} {hr : 0 < r} {action : A → Action Word} {header : ℕ → Word}
    {place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r)))} {xs : List A}
    (valid : t.Valid hr H action S header place xs) (w : A → M) :
    t.weight w = (xs.map w).prod := Team.prod_block_weights w valid.2.1

/-- Passing the local boundary and send tests forces the global chronological memory
record, including the guessed old words at store instructions. -/
theorem History.Valid.records_eq [LinearOrder Word] [Zero Word] {r h H S : ℕ}
    {t : History A Word r h} {hr : 0 < r} {action : A → Action Word} {header : ℕ → Word}
    {place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r)))} {xs : List A}
    (valid : t.Valid hr H action S header place xs)
    (fit : (accesses action S header xs).length ≤ 2 ^ (h + Nat.clog 2 r)) :
    t.records = TeamRecords.transcript (fun _ => 0) (accesses action S header xs) := by
  obtain ⟨_, _, _, hm, hs, hb⟩ := valid
  apply (TeamSorting.existsUnique_boundary_iff_transcript hr t.sends _ hs hm (accesses_timed ..)
    (slotInput_perm place t.records (hm.length_eq ▸ fit))).mp
  refine ⟨t.boundary, hb, fun other ho => ?_⟩
  exact TeamSorting.boundary_ext (Nat.two_pow_pos h) _
    (fun v => ho (TeamSorting.owner hr v) ⟨v, rfl⟩) (fun v => hb (TeamSorting.owner hr v) ⟨v, rfl⟩)

/-- Below the effective tick capacity, a path has one accepted typed history at every
fixed physical placement of its records. Neither old words nor sorting sends contribute
additional path multiplicity. -/
theorem existsUnique_history [LinearOrder Word] [Zero Word] {r : ℕ} (hr : 0 < r)
    (h H maxBurst : ℕ) (action : A → Action Word) (S : ℕ) (header : ℕ → Word)
    (place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r)))) (xs : List A)
    (bounded : ∀ x ∈ xs, (action x).extra ≤ maxBurst)
    (cap : RAMBuckets.cost (fun x => (action x).extra) xs ≤ r * (H - maxBurst))
    (fit : (accesses action S header xs).length ≤ 2 ^ (h + Nat.clog 2 r)) :
    ∃! t : History A Word r h, t.Valid hr H action S header place xs := by
  obtain ⟨bs, hb, hub⟩ := Team.existsUnique_teamBlocks _ H maxBurst r xs bounded cap
  let es := accesses action S header xs
  let rs := TeamRecords.transcript (fun _ => 0) es
  have hm : TeamRecords.Matches es rs := TeamRecords.matches_transcript ..
  have ht : TeamRecords.Timed es := accesses_timed ..
  obtain ⟨ss, hs, hus⟩ := TeamSorting.existsUnique_sends hr h (slotInput place rs)
  have hp := slotInput_perm place rs (hm.length_eq ▸ fit)
  obtain ⟨boundary, hboundary, unique_boundary⟩ :=
    (TeamSorting.existsUnique_boundary_iff_transcript hr ss _ hs hm ht hp).mpr rfl
  let t : History A Word r h := ⟨bs, rs, ss, boundary⟩
  refine ⟨t, ⟨hb.1, hb.2.1, hb.2.2, hm, hs, hboundary⟩, ?_⟩
  intro t' hv
  obtain ⟨bs', rs', ss', boundary'⟩ := t'
  obtain rfl : rs' = rs := hv.records_eq fit
  obtain ⟨hn', hf', hb', _, hs', hc'⟩ := hv
  obtain rfl : bs' = bs := hub bs' ⟨hn', hf', hb'⟩
  obtain rfl := hus ss' hs'
  obtain rfl := unique_boundary boundary' hc'
  rfl

/-- Quantitative, weight-preserving transcript extension at the exact tick cutoff of
Lemma 7.1, uniformly in team size. The prescribed initialization field can include the
literal, exterior links and optional second pin field (at most `3H` bits per processor). -/
theorem eventually_unique_weighted_history {M : Type*} [Monoid M] [LinearOrder Word] [Zero Word]
    {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3 / 2) (action : A → Action Word) (w : A → M) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, ∀ hr : 0 < r, ∀ S : ℕ, S ≤ r * (3 * TeamScales.block ξ n) →
      ∀ (header : ℕ → Word) (xs : List A),
      (∀ x ∈ xs, (action x).extra ≤ TeamScales.width n (1 / 2)) →
      RAMBuckets.cost (fun x => (action x).extra) xs ≤ TeamScales.ticks ξ r n →
      let h := Nat.clog 2 (4 * TeamScales.block ξ n)
      ∀ place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r))), ∃! t : History A Word r h,
        t.Valid hr (TeamScales.block ξ n) action S header place xs ∧ t.weight w = (xs.map w).prod := by
  filter_upwards [TeamScales.eventually_ticks_fit hξ hξ'] with n hcap
  intro r hr S hi header xs bounded ht h place
  have hc := ht.trans (hcap r hr).le
  have hp := accesses_length_le action header xs hi (hc.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..)))
  obtain ⟨t, hv, hu⟩ := existsUnique_history hr h _ _ action S header place xs bounded hc hp
  exact ⟨t, ⟨hv, hv.weight_eq w⟩, fun t' ht' => hu t' ht'.1⟩

end TeamTranscript

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamTapeHandoffLink

/-!
# Physical sender and receiver on a shared team link

The sender builds its message from the local field stacks before comparing it
with the guessed link. At the other endpoint the receiver reads those same
shared bits before the next part of its incident stream.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff.Link

open VPVNP.RAMTape

variable {w k : ℕ}

/-- The codec workspace and the independent incoming guess of the outgoing wire. -/
abbrev Port (k : ℕ) := Codec.Port k ⊕ Unit

/-- The fixed states of the sender's word serializer and bit comparison. -/
abbrev State (k : ℕ) := (Codec.serialize k).State ⊕ CompareState

private def afterWrite : Option (Codec.serialize k).State → State k
  | some q => .inl q
  | none => .inr (.left true)

private def comparePort : Bool → Port k
  | false => .inl .wire
  | true => .inr ()

private theorem comparePort_injective : Function.Injective (@comparePort k) := by
  intro x y h
  cases x <;> cases y <;> first | rfl | cases h

/-- The sender serializes the locally computed fields onto its wire workspace,
then compares that stack with the physical candidate until the first end test. -/
def sender (k : ℕ) : StackCode (Port k) (State k)
  | .inl q => ((Codec.serialize k).body.code q).rename Sum.inl afterWrite
  | .inr q => (compareCode q).rename comparePort Sum.inr

/-- Workspace with the local successor fields and the physical guess on a separate stack. -/
def senderBank (f : Frame w k) (raw : List Bool) : Stacks (Port k) :=
  Sum.elim (Codec.bank f []) (fun _ => raw)

/-- Sender execution starts at the entry instruction of the width-independent serializer. -/
def entry (k : ℕ) : State k := .inl (Codec.serialize k).body.entry

/-- Every raw guess, including a truncated or overlong one, reaches the comparison outcome
after the stated number of bit instructions. Only the wire and guess stacks may be consumed. -/
theorem sender_run (f : Frame w k) (raw : List Bool) :
    ∃ out, StackRuns (sender k)
      ((k + 2) * (5 * w + 2) + 8 + (2 * min (1 + (k + 2) * w) raw.length + 2))
      (entry k) (senderBank f raw) (.inr (.done (decide (f.bits = raw)))) out ∧
      ∀ p : Codec.Port k, p ≠ .wire → out (.inl p) = Codec.bank f [] p := by
  let start := senderBank f raw
  let staged := Function.update (Codec.bank f []) .wire f.bits
  let mid : Stacks (Port k) := Sum.elim staged (fun _ => raw)
  have serialize := Codec.serialize_runs f []
  rw [List.append_nil] at serialize
  have first := serialize.lift (target := sender k) Sum.inl Sum.inl_injective
    afterWrite start (fun q h => by cases q <;> first | rfl | contradiction)
  have hstart : installStacks Sum.inl start (Codec.bank f []) = start :=
    installStacks_eq Sum.inl_injective start _ (fun _ => rfl)
  have hmid : installStacks Sum.inl start staged = mid := by
    apply installStacks_frame (target := mid) (small := staged) Sum.inl_injective (fun _ => rfl)
    intro p hp
    cases p with
    | inl p => exact (hp p rfl).elim
    | inr => rfl
  rw [hstart, hmid] at first
  obtain ⟨lastStacks, comparison⟩ := outgoing_checked f raw
  have last := comparison.lift (target := sender k) comparePort comparePort_injective
    Sum.inr mid (fun _ _ => rfl)
  have hcmp := installStacks_eq comparePort_injective mid (streams f.bits raw)
    (fun b => by
      cases b with
      | false => exact Function.update_self .wire f.bits (Codec.bank f [])
      | true => rfl)
  rw [hcmp] at last
  refine ⟨_, first.trans last, ?_⟩
  intro p hp
  have outside : ∀ b, comparePort b ≠ Sum.inl p := by
    intro b
    cases b <;> simp [comparePort, hp.symm]
  rw [installStacks_outside _ _ outside]
  exact Function.update_of_ne hp ..

/-- A physical guess admits an accepting sender execution exactly when it equals
the locally prescribed frame, including the zero PC and registers at a halt. -/
theorem sender_accept_iff (f : Frame w k) (raw : List Bool) :
    (∃ t out, StackRuns (sender k) t (entry k) (senderBank f raw) (.inr (.done true)) out) ↔
      f.bits = raw := by
  obtain ⟨s, run, _⟩ := sender_run f raw
  constructor
  · rintro ⟨t, out, accept⟩
    let bound := (k + 2) * (5 * w + 2) + 8 + (2 * min (1 + (k + 2) * w) raw.length + 2)
    have a := accept.paths (bound + 1)
    have b := run.paths (t + 1)
    rw [show bound + 1 + t = t + 1 + bound by omega, b] at a
    simpa [stackPaths, sender, compareCode, StackOp.rename] using a
  · intro h
    exact ⟨_, s, by simpa only [h, decide_true] using run⟩

/-- The actual accepting sender branch determines every field read by the next endpoint,
leaves its incident suffix available, and allows just one typed interpretation of the guess. -/
theorem receiver_of_accept (f : Frame w k) (raw suffix : List Bool) {t : ℕ}
    {out : Stacks (Port k)} (accept : StackRuns (sender k) t (entry k) (senderBank f raw)
      (.inr (.done true)) out) :
    (Codec.decode k).Runs ((k + 2) * (6 * w + 2) + 3)
        (Codec.incoming k w (raw ++ suffix)) (Codec.bank f suffix) ∧
      ∃! g : Frame w k, g.bits = raw := by
  have he := (sender_accept_iff f raw).mp ⟨t, out, accept⟩
  exact ⟨he ▸ Codec.decode_runs f suffix, unique_frame_on_link raw f he⟩

/-- A raw halt with a separately supplied PC, register file and timestamp passes the
physical sender check exactly for the canonical zeros and the prescribed elapsed time. -/
theorem halted_candidate_iff (pc ticks guessTime : VPVNP.BurstRAM.Word w)
    (regs : Fin k → VPVNP.BurstRAM.Word w) :
    let f : Frame w k := .accepted ticks
    let raw := true :: (Frame.live pc regs guessTime).words.flatMap VPVNP.BurstRAM.wordBits
    (∃ t out, StackRuns (sender k) t (entry k) (senderBank f raw) (.inr (.done true)) out) ↔
      pc = 0 ∧ regs = (fun _ => 0) ∧ guessTime = ticks := by
  intro f raw
  rw [sender_accept_iff]
  constructor
  · intro h
    have he : (Frame.live 0 (fun _ : Fin k => 0) ticks).bits =
        (Frame.live pc regs guessTime).bits := by
      apply congrArg (List.cons false)
      simpa only [f, Frame.words, List.ofFn_const] using (List.cons.inj h).2
    obtain ⟨hpc, hregs, htime⟩ := Frame.live.inj (Frame.bits_injective he)
    exact ⟨hpc.symm, hregs.symm, htime.symm⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp only [f, raw, Frame.bits, Frame.halted, Frame.words, List.ofFn_const]

end TeamTapeHandoff.Link

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamTapeHandoffStep

/-!
# Executable admission of a single team RAM instruction

Before entering an ordinary or private instruction, this control reads the
remaining local and global capacities. On a successful test it performs the
four word-kernel updates in the same register bank. Handoffs and rejections
exit directly from the comparison code with the entire bank untouched.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine

/-- The pre-instruction code has separate guard, clock-update and terminal phases. -/
inductive StepState where
  | guard (q : GuardState)
  | charge (q : chargeCode.State)
  | done (d : Decision)
  deriving Fintype

private def stepPorts : GuardPort → ISA.Port 6 0
  | .remaining => .reg 0
  | .global => .reg 1
  | .burst => .reg 3
  | .tmp => .work 0
  | .out => .work 1

private theorem stepPorts_injective : Function.Injective stepPorts := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

private def dispatch : GuardState → StepState
  | .done .execute => .charge chargeCode.body.entry
  | .done d => .done d
  | q => .guard q

/-- Branch to the charged instruction, unchanged handoff, or rejected clock overrun.
The row table depends only on the fixed layout and is independent of word width. -/
def stepCode : StackCode (ISA.Port 6 0) StepState
  | .guard q => (guardCode q).rename stepPorts dispatch
  | .charge q => (chargeCode.body.code q).rename id (fun next => next.elim (.done .execute) StepState.charge)
  | .done d => .halt (d != .reject)

/-- The six physical counter words on returning from a successful charge. -/
def chargedRegisters {w : ℕ} (l g elapsed q : Word w) : Fin 6 → Word w :=
  ![packed w (l.val-(1+q.val)), packed w (g.val-(1+q.val)), packed w (elapsed.val+(1+q.val)),
    q, (1 : Word w), packed w (1+q.val)]

/-- Local capacity is tested first. Exactly the execute branch commits new counters,
and the saved data outside these six clock registers are preserved in every case. -/
theorem step_run {w : ℕ} (l g elapsed q : Word w) (persist : Word w) (log : PrivateRAM.WriteLog w) :
    ∃ T ≤ 2*(8*w+2) + 600*(w+1)^2, StackRuns stepCode T (.guard (.scan false (.left true)))
      (ISA.bank Fin.elim0 persist (chargeRegisters l g elapsed q) log) (.done (decision l.val g.val q.val))
      (ISA.bank Fin.elim0 persist (if decision l.val g.val q.val = .execute then chargedRegisters l g elapsed q
        else chargeRegisters l g elapsed q) log) := by
  let s := ISA.bank Fin.elim0 persist (chargeRegisters l g elapsed q) log
  let cost := if l.val ≤ q.val then 8*w+2 else 2*(8*w+2)
  have hb : cost ≤ 2*(8*w+2) := by dsimp [cost]; split <;> omega
  have hguard := (guard_run l g q).lift stepPorts stepPorts_injective dispatch s (target := stepCode) (by
    intro u h
    cases u with
    | scan => rfl
    | done d => simp [guardCode] at h)
  have hi : installStacks stepPorts s (guardBank l g q) = s :=
    installStacks_eq stepPorts_injective _ _ (by intro p; cases p <;> rfl)
  rw [hi] at hguard
  cases hdec : decision l.val g.val q.val with
  | handoff =>
    exact ⟨cost, hb.trans (Nat.le_add_right ..), by simpa only [hdec, dispatch, reduceCtorEq,
      ↓reduceIte] using hguard⟩
  | reject =>
    exact ⟨cost, hb.trans (Nat.le_add_right ..), by simpa only [hdec, dispatch, reduceCtorEq,
      ↓reduceIte] using hguard⟩
  | execute =>
    obtain ⟨t, ht, hcharge⟩ := charge_run l g elapsed q hdec persist log
    let label (u : Option chargeCode.State) : StepState := u.elim (.done .execute) StepState.charge
    have hc := hcharge.lift id Function.injective_id label s (target := stepCode) (by
      intro u hu; cases u with | none => contradiction | some _ => rfl)
    have hid (b : Stacks (ISA.Port 6 0)) : installStacks id s b = b :=
      funext fun p => installStacks_at Function.injective_id s b p
    rw [hid, hid] at hc
    rw [hdec] at hguard
    exact ⟨cost+t, Nat.add_le_add hb ht, by simpa only [label, dispatch, Option.elim_none,
      Option.elim_some, ↓reduceIte, cost, s, chargedRegisters] using hguard.trans hc⟩

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamTapeSortingFields

/-! # Raw exchange assignments for the team memory sort

One five-word message crosses each list boundary. On every sorting layer one binary
block travels from each source to its XOR partner. The old parser's three auxiliary
control words are filled with a fixed bit pattern and are absent from the assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting

open VPVNP BurstRAM RAMLayout RAMMemory RAMSerialization RAMSort RAMTape RAMBoundary

/-- Raw shared link assignments. A raw slot is five fixed-width words, equivalently
`5*w` independently supplied bits via `RAMSerialization.arrayBits`. -/
abbrev Fields (d e w : ℕ) :=
  (Fin (2^d - 1) → RawSlot w) × (Layer d → Word d → Fin (blockBits (2^e) w) → Bool)

variable {d e w : ℕ}

/-- Fixed-width input array read by the existing named-stack post-pass. -/
def embedFields (a : Fields d e w) : SendArrays d (2^e) w :=
  (fun i => arrayBits 8 w (Fin.append (fun _ : Fin 3 => 0) (a.1 i)), a.2)

/-- Predecessor payload, clamped to zero before the first block. -/
def incoming (a : Fields d e w) (v : Word d) : RawSlot w :=
  if h : 0 < v.val then a.1 ⟨v.val-1, by have := v.isLt; omega⟩ else fun _ => 0

/-- Outgoing last-slot payload, clamped to zero after the last block. -/
def outgoing (a : Fields d e w) (v : Word d) : RawSlot w :=
  if h : v.val+1 < 2^d then a.1 ⟨v.val, by omega⟩ else fun _ => 0

/-- Parsed memory links at the physical sorting and boundary positions. -/
def memory (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (a : Fields d e w) :=
  (unpackMessages (parseMessages hw hc (embedFields a))).memory

private theorem parseBoundary (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (a : Fields d e w)
    (i : Fin (2^d-1)) :
    (memory hw hc a).lastRecords i = (parsedSlot hw (a.1 i)).record := by
  change ((successorFormat hw hc).parse ((arrayBits 8 w).symm ((embedFields a).1 i))).lastRecord.map _ = _
  simp [embedFields, successorFormat, parsedSlot]

/-- Raw boundary positions decode to the successor and predecessor in the shared assignment. -/
theorem parsed_edges (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (a : Fields d e w) (v : Word d) :
    (parsedSlot hw (incoming a v)).record = RAMBoundary.receive (memory hw hc a).lastRecords v ∧
    (parsedSlot hw (outgoing a v)).record = RAMBoundary.outgoing (memory hw hc a).lastRecords v := by
  constructor
  · rcases v with ⟨i, hi⟩
    cases i with
    | zero => rfl
    | succ i =>
      change _ = (memory hw hc a).lastRecords ⟨i, by omega⟩
      rw [parseBoundary]
      simp [incoming]
  · by_cases hv : v.val+1 < 2^d
    · simp [outgoing, RAMBoundary.outgoing, hv, parseBoundary]
    · simp [outgoing, RAMBoundary.outgoing, hv]; rfl

/-- A raw assignment passes all format checks at this site. The two endpoint checks
include empty records with nonzero payload or unrecognized tags. -/
def FormatAt (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (a : Fields d e w) (v : Word d) : Prop :=
  SortReplay.Canonical hw (incoming a v) ∧ SortReplay.Canonical hw (outgoing a v) ∧
    SortCanonical hw hc (embedFields a) v

/-- Encode all typed messages, using the exact format of a boundary record and of a
sorting block, with every empty slot canonically zero. -/
def encodeFields (hw : 2 ≤ w) (m : MemoryMessages (2+e) d w) (hf : m.FitsWord) : Fields d e w :=
  (fun i => (recordFormat hw).words (narrowSlot (m.lastRecords i) (hf.2 i)),
   fun l v => (blockFormat (2^e) hw).encode (fun i =>
     narrowSlot (m.sortSends l v ((recordPosition e).symm i)).record (hf.1 l v _)))

/-- Packing and parsing recover both families of messages exactly. -/
theorem memory_encode (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w)
    (m : MemoryMessages (2+e) d w) (hf : m.FitsWord) :
    memory hw hc (encodeFields hw m hf) = m := by
  apply MemoryMessages.ext
  · funext l v i
    apply congrArg OrderedSlot.mk
    change (((blockFormat (2^e) hw).parse ((arrayBits _ w).symm
      ((encodeFields hw m hf).2 l v))) (recordPosition e i)).map _ = _
    simp only [encodeFields, Format.encode, Equiv.symm_apply_apply, Format.parse_words,
      Equiv.symm_apply_apply, widen_narrowSlot]
  · funext i
    rw [parseBoundary]
    simp only [parsedSlot, encodeFields, Format.parse_words, widen_narrowSlot]

/-- Every true typed exchange has a well-formed encoding at every owner and peer. -/
theorem format_encode (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w)
    (m : MemoryMessages (2+e) d w) (hf : m.FitsWord) (v : Word d) :
    FormatAt hw hc (encodeFields hw m hf) v := by
  constructor
  · by_cases hv : 0 < v.val
    · simp [SortReplay.Canonical, incoming, hv, encodeFields, Format.parse_words]
    · simp only [incoming, dite_eq_right hv]; rfl
  constructor
  · by_cases hv : v.val+1 < 2^d
    · simp [SortReplay.Canonical, outgoing, hv, encodeFields, Format.parse_words]
    · simp only [outgoing, dite_eq_right hv]; rfl
  · intro l
    simp only [messageBits, parseMessages, embedFields, encodeFields, Format.encode,
      Equiv.symm_apply_apply, Format.parse_words]
    exact ⟨rfl, rfl⟩

/-- Sender canonicality and equality of the parsed data determine every individual link
bit. In particular a malformed last-slot message cannot create a second transcript. -/
theorem fields_eq_encode (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w)
    (a : Fields d e w) (m : MemoryMessages (2+e) d w) (hf : m.FitsWord)
    (ha : ∀ v, FormatAt hw hc a v) (hm : memory hw hc a = m) : a = encodeFields hw m hf := by
  subst m
  apply Prod.ext
  · funext i
    have hi := i.isLt
    let v : Word d := ⟨i.val, by omega⟩
    have ho : outgoing a v = a.1 i := by simp [outgoing, v, show i.val+1 < 2^d by omega]
    have hcan := (ha v).2.1
    rw [ho] at hcan
    have hword := parseBoundary hw hc a i
    let parsed := (recordFormat hw).parse (a.1 i)
    have hparsed : narrowSlot ((memory hw hc a).lastRecords i) (hf.2 i) = parsed := by
      have he := widen_narrowSlot ((memory hw hc a).lastRecords i) (hf.2 i)
      exact (Option.map_injective WordRecord.record_injective) (he.trans hword)
    change a.1 i = (recordFormat hw).words _
    exact hcan.symm.trans (congrArg (recordFormat hw).words hparsed.symm)
  · funext l v
    have hcan := ((ha v).2.2 l).1
    change a.2 l v = (blockFormat (2^e) hw).encode _ at hcan ⊢
    rw [hcan]
    apply congrArg (blockFormat (2^e) hw).encode
    funext i
    apply Option.map_injective WordRecord.record_injective
    rw [widen_narrowSlot]
    simp [memory, unpackMessages]

end TeamTapeSorting

end BorderVNP
end Computability
end OAI

end
