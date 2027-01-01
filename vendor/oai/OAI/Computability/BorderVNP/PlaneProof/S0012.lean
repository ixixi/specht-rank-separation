module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0000
public import OAI.Computability.VPVNP.RAMBitTranscript
public import OAI.Computability.BorderVNP.PlaneProof.S0001
public import OAI.Computability.VPVNP.AffinePinIndex
public import OAI.Computability.VPVNP.RAMTapeRun
public import OAI.Computability.VPVNP.RAMRecordIndex
public import OAI.Computability.VPVNP.RAMSortFieldEquiv
public import Mathlib.Data.Nat.Log
public import OAI.Computability.BorderVNP.PlaneProof.S0002
public import OAI.Computability.VPVNP.RAMTapeSuccessorFields
public import OAI.Computability.VPVNP.RAMTapeSuccessorRecord

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalAdvice

/-!
# The parameter and advice scales at the border

Section 9 takes a batch size `r = ⌊2^(n^ρ)⌋`, a hypothesized circuit size
`m₀ = ⌊2^(n^σ)⌋`, and `M = m₀ + n + ⌈log₂(r+1)⌉`. The residue advice,
the matrix pin and the path algorithm occupy only a polynomial in `M`.
The estimates below use the exact integer roundings from the manuscript.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter

/-- Stretched-exponential integer bound used for both the candidate size
and the much larger number of processors. -/
noncomputable def stretch (a : ℝ) (n : ℕ) : ℕ := ⌊(2 : ℝ) ^ ((n : ℝ) ^ a)⌋₊

/-- Size parameter for the chart, finite field and residue algorithm. -/
noncomputable def adviceScale (σ ρ : ℝ) (n : ℕ) : ℕ :=
  stretch σ n + n + Nat.clog 2 (stretch ρ n + 1)

private theorem eventually_rpow_le_stretch {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) ^ a ≤ (2 : ℝ) ^ ((n : ℝ) ^ σ) := by
  have hs := (tendsto_rpow_atTop hσ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ho := ((isLittleO_rpow_exp_pos_mul_atTop (a / σ)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))).comp_tendsto hs).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [ho] with n hn
  change ‖((n : ℝ) ^ σ) ^ (a / σ)‖ ≤ 1 / 2 * ‖Real.exp (Real.log 2 * (n : ℝ) ^ σ)‖ at hn
  rw [← Real.rpow_mul (Nat.cast_nonneg _), show σ * (a / σ) = a by field_simp,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    at hn
  linarith

private theorem clog_stretch_le {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 ≤ ρ) :
    ∀ᶠ n : ℕ in atTop, Nat.clog 2 (stretch ρ n + 1) ≤ stretch σ n := by
  filter_upwards [eventually_rpow_le_stretch hσ ρ, eventually_ge_atTop 1] with n hn hnpos
  have hone := Real.one_le_rpow (show 1 ≤ (n : ℝ) by exact_mod_cast hnpos) hρ
  have hf := Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) ^ σ))
  change _ < (stretch σ n : ℝ) + 1 at hf
  have hexp : (n : ℝ) ^ ρ ≤ (stretch σ n : ℝ) := by
    linarith
  have hlt : (n : ℝ) ^ ρ < (stretch σ n : ℝ) := by
    by_cases heq : (n : ℝ) ^ ρ = 1
    · have h : 2 ≤ (2 : ℝ) ^ ((n : ℝ) ^ σ) := by linarith
      have hh : 2 ≤ stretch σ n := Nat.le_floor h
      rw [heq]
      exact_mod_cast (by omega : 1 < stretch σ n)
    · linarith
  have hb := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
  rw [Real.rpow_natCast] at hb
  have hlo := Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ ((n : ℝ) ^ ρ))
  change (stretch ρ n : ℝ) ≤ _ at hlo
  have hlt' : stretch ρ n < 2 ^ stretch σ n := by exact_mod_cast hlo.trans_lt hb
  exact Nat.clog_le_of_le_pow hlt'

/-- A single threshold in `n` suffices for all sufficiently small quantities
with a *fixed* polynomial bound in `M`, including their constant factors.
The coefficients and exponents of the polynomial may depend on the chosen
shortening, field characteristic, and fixed algorithm. -/
theorem advice_polynomial_lt_batch {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ) (A d : ℕ) :
    ∀ᶠ n : ℕ in atTop, A * adviceScale σ ρ n ^ d < stretch ρ n := by
  have hgap := (tendsto_rpow_atTop (sub_pos.mpr hσρ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  let K : ℕ := A * 3 ^ d + 2
  filter_upwards [clog_stretch_le hσ (hσ.trans hσρ).le, eventually_rpow_le_stretch hσ 1,
    hgap.eventually_ge_atTop (d + (K : ℝ) + 1), eventually_ge_atTop 1] with n hlog hn hgap hnpos
  rw [Real.rpow_one] at hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hnpos
  have hpos := zero_lt_one.trans_le hn'
  let x : ℝ := (n : ℝ) ^ σ
  have hx : 1 ≤ x := Real.one_le_rpow hn' hσ.le
  have hm : (adviceScale σ ρ n : ℝ) ≤ 3 * 2 ^ x := by
    have hb := Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ ((n : ℝ) ^ σ))
    have hb' : (stretch σ n : ℝ) ≤ 2 ^ x := hb
    have hl' : (Nat.clog 2 (stretch ρ n + 1) : ℝ) ≤ stretch σ n := by exact_mod_cast hlog
    simp only [adviceScale, Nat.cast_add]
    change 2 * (n : ℝ) ≤ 2 ^ x at hn
    linarith
  have hKnat : K ≤ 2 ^ K := (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hK : (K : ℝ) ≤ (2 : ℝ) ^ (K : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hKnat
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hdom : x * d + K ≤ (n : ℝ) ^ ρ := by
    have hg := mul_le_mul_of_nonneg_right hgap hxpos.le
    change (_ : ℝ) * x ≤ (n : ℝ) ^ (ρ - σ) * (n : ℝ)^σ at hg
    rw [← Real.rpow_add hpos, sub_add_cancel] at hg
    have hKx := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg K)
    nlinarith
  have hbig : (A : ℝ) * (adviceScale σ ρ n : ℝ) ^ d + 1 < (2 : ℝ) ^ ((n : ℝ) ^ ρ) := by
    let y : ℝ := 2 ^ (x * d)
    have hy : 1 ≤ y := Real.one_le_rpow (by norm_num) (by positivity)
    have hpd := pow_le_pow_left₀ (Nat.cast_nonneg _) hm d
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ)^x) d, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)] at hpd
    have hp := mul_le_mul_of_nonneg_left hpd (Nat.cast_nonneg A)
    calc
      _ < (K : ℝ) * y := by
        change (A : ℝ) * _ ≤ (A : ℝ) * (3 ^ d * y) at hp
        simp only [K, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        nlinarith
      _ ≤ (2 : ℝ) ^ (K : ℝ) * y := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = (2 : ℝ) ^ (x * d + K) := by rw [Real.rpow_add (by norm_num)]; dsimp [y]; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hdom
  exact Nat.succ_le_iff.mp (Nat.le_floor (by push_cast; linarith : ((A * adviceScale σ ρ n ^ d + 1 : ℕ) : ℝ) ≤ _))

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamTapeSortingRecords

/-!
# Sorting physical read/write pairs for team probes

The named-stack memory pass checks the old word on reads. To check it on *every*
companion-paper probe, each probe is expanded into a read of its `before` field and a
write of its `after` field. They have consecutive ordinals at the same address and
logical time. Thus the existing fixed verifier checks exactly the four-word relation,
including overwrites and time-zero input initializations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting

open VPVNP BurstRAM RAMMemory RAMSort RAMSerialization

variable {w h d : ℕ}

/-- Parse bounded emitted records on the initial wires. The optional value marks padding. -/
def wire (x : ℕ → Option (WordRecord w)) (i : ℕ) : OrderedSlot (Word w) :=
  ⟨(x i).map WordRecord.record⟩

/-- All active records in the finite physical input before sorting. -/
def occupied (b : ℕ) (x : ℕ → Option (WordRecord w)) : List (RAMMemory.Record (Word w)) :=
  (List.ofFn (block b 0 (wire x))).filterMap OrderedSlot.record

/-- A four-word probe is representable if its address, doubled address with a phase bit,
and logical tick fit the physical word. The before/after payloads already have this width. -/
def ProbeFits (r : TeamRecords.Record (Word w)) : Prop :=
  2 * r.address + 1 < 2^w ∧ r.tick < 2^w

/-- The physical pair to emit into the sorting buffer for a single bounded probe. -/
def wordPair (r : TeamRecords.Record (Word w)) (hr : ProbeFits r) : List (WordRecord w) :=
  [WordRecord.ofRecord (TeamRecords.inputRecord r)
      ⟨by have := hr.1; change r.address < 2^w; omega, hr.2,
        by have := hr.1; change 2 * r.address < 2^w; omega⟩,
    WordRecord.ofRecord (TeamRecords.outputRecord r)
      ⟨by have := hr.1; change r.address < 2^w; omega, hr.2, hr.1⟩]

/-- Reading the serialized pair produces precisely the two chronological memory records. -/
theorem wordPair_decode (r : TeamRecords.Record (Word w)) (hr : ProbeFits r) :
    (wordPair r hr).map WordRecord.record = TeamRecords.pair r := rfl

/-- One extra address bit suffices for the phase ordinal of both physical records. -/
theorem doubledAddress_fits {address : ℕ} (ha : address < 2^w) :
    2*address+1 < 2^(w+1) := by rw [pow_succ]; omega

private theorem sortedFlat (x : ℕ → Option (WordRecord w)) :
    RAMBoundary.flat (sortedBlock h d (wire x)) =
      (List.ofFn (sort (h+d) true (block (h+d) 0 (wire x)))).map OrderedSlot.record := by
  let y := runPhases (h+d) (wire x)
  have eq := flatten_ofFn_blocks h d (fun i => (y i).record)
  calc
    _ = List.ofFn (block (h+d) 0 (fun i => (y i).record)) := eq
    _ = (List.ofFn (block (h+d) 0 y)).map OrderedSlot.record := by rw [List.map_ofFn]; rfl
    _ = _ := by simp only [y, block_runPhases, Nat.zero_mod, decide_true]

/-- The old bitonic memory verifier on read/write pairs accepts precisely the unique
companion-paper path transcript. Local checks also force all sorting and boundary messages. -/
theorem pairedMemory_iff_transcript (x : ℕ → Option (WordRecord w)) (m : MemoryMessages h d w)
    {es : List (TeamRecords.Access (Word w))} {rs : List (TeamRecords.Record (Word w))}
    (he : TeamRecords.Matches es rs) (ht : TeamRecords.Timed es)
    (hp : (rs.flatMap TeamRecords.pair).Perm (occupied (h+d) x)) :
    (∀ v, MemoryAt m v (block h v.val (wire x))) ↔
      m = actualMemoryMessages h d (wire x) ∧ rs = TeamRecords.transcript (fun _ => 0) es := by
  let ys := List.ofFn (sort (h+d) true (block (h+d) 0 (wire x)))
  let zs := ys.map OrderedSlot.record
  have hz : zs.Pairwise fun a b => paddedKey a ≤ paddedKey b := by
    apply List.pairwise_map.mpr
    exact List.pairwise_ofFn.mpr fun _ _ hij => paddedKey_mono (sort_monotone _ _ hij.le)
  have hperm : (rs.flatMap TeamRecords.pair).Perm (zs.filterMap id) := by
    have hs := (sort_perm (h+d) true (block (h+d) 0 (wire x))).symm.filterMap OrderedSlot.record
    simpa only [zs, ys, List.filterMap_map, Function.id_comp] using hp.trans hs
  have hchron := TeamRecords.pair_chronological (TeamRecords.chronological_of_matches he ht)
  have hzread := predecessorCheck_iff_readsCorrect hperm hchron (addressSorted_of_padded_sort hperm hchron hz)
  rw [memoryAt_iff, sortedFlat]
  exact and_congr_right' <| (paddedCheck_iff_filter hz none).trans <| hzread.trans <|
    (TeamRecords.memoryCheck_pair rs _).trans (TeamRecords.memoryCheck_iff_transcript he _)

/-- All true exchange records fit the physical words because comparisons only move complete
input slots. This includes every last-slot boundary record. -/
theorem actualFits (x : ℕ → Option (WordRecord w)) :
    (actualMemoryMessages h d (wire x)).FitsWord := by
  let P (s : OrderedSlot (Word w)) := ∀ t ∈ s.record, RecordFitsWord t
  have hx : ∀ i, P (wire x i) := by
    intro i t ht
    change (x i).map WordRecord.record = some t at ht
    obtain ⟨z, _, rfl⟩ := Option.map_eq_some_iff.mp ht
    exact ⟨z.address.isLt, z.startCost.isLt, z.ordinal.isLt⟩
  exact ⟨fun l v i => actual_sortSends_preserves _ _ hx l v i,
    fun j => runPhases_preserves _ hx _⟩

end TeamTapeSorting

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamBurstProbeEntry

/-! # Validating a burst and initializing its physical countdown

The guard decides the two bounds before expanding the binary length. On a legal
interval the entry routine copies and decodes the length into one marker per probe.
An illegal interval reaches an explicit rejecting halt after one additional pop.
The cursor, requested length, public cap and empty private input remain available.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstEntry

open VPVNP BurstRAM RAMTape

/-- Physical operands of the guard, the loop countdown, the decoder reversal scratch
and the private input stack that the loop will populate. -/
inductive Port
  | guard (p : TeamBurstGuard.Port)
  | marks
  | high
  | privateInput
  deriving DecidableEq, Fintype

/-- The guard scratch and the three additional ports are clean at callback entry. -/
structure Ready {w : ℕ} (a q c : Word w) (s : Stacks Port) : Prop where
  /-- Little-endian operands and empty comparison scratch. -/
  operands : TeamBurstGuard.Ready a q c (s ∘ Port.guard)
  /-- The old countdown has been consumed. -/
  marks : s .marks = []
  /-- The decoder starts with empty reversal scratch. -/
  high : s .high = []
  /-- The private submachine receives a fresh input buffer. -/
  input : s .privateInput = []

private def check := TeamBurstGuard.program.onPorts Port.guard
private abbrev flag := Port.guard .flag

private def marked (s : Stacks Port) (b : Bool) := Function.update s flag (b :: s flag)

private theorem check_runs {w : ℕ} {a q c : Word w} {s : Stacks Port} (h : Ready a q c s) :
    check.Runs (18*w+8) s (marked s (decide (q.val ≤ c.val ∧ a.val+q.val ≤ 2^w))) := by
  refine TeamBurstGuard.program.runs_onPorts_framed (ports := Port.guard) (fun _ _ he => Port.guard.inj he) (TeamBurstGuard.runs a q c _
    h.operands) (fun _ => rfl) ?_ ?_
  · intro k
    by_cases hk : k = .flag <;> simp [marked, flag, hk]
  · intro k hk
    exact Function.update_of_ne (Ne.symm (hk .flag)) ..

private def decodePorts : AffinePin.Index.Port → Port
  | .bits => .guard .lengthCopy
  | .high => .high
  | .index => .marks
  | .tmp => .guard .temp

private def load : FiniteRoutine Port :=
  (SuccessorFields.prependCopy (.guard .length) (.guard .lengthCopy) (.guard .temp)).followedBy
    (AffinePin.Index.decode.onPorts decodePorts)

/-- A single fixed physical entry, independent of word width, cap and burst length. -/
def program : FiniteRoutine Port :=
  check.followedBy (.ofRoutine (Routine.popCase flag (.halt false) (.halt false) load.body))

/-- Post-entry bank. The sole change is the installation of the unary countdown. -/
def prepared (s : Stacks Port) (q : ℕ) := Function.update s .marks (List.replicate q true)

private theorem load_runs {w : ℕ} {a q c : Word w} {s : Stacks Port} (h : Ready a q c s) :
    ∃ t ≤ 7*q.val+11*w+4, load.Runs t s (prepared s q.val) := by
  let mid := Function.update s (.guard .lengthCopy) (wordBits q)
  have hq : s (.guard .length) = wordBits q := h.operands.length
  have hcopy : s (.guard .lengthCopy) = [] := h.operands.lengthCopy
  have ht : s (.guard .temp) = [] := h.operands.temp
  have copy := SuccessorFields.prependCopy_runs (.guard .length) (.guard .lengthCopy) (.guard .temp)
    (by decide) (by decide) (by decide) s ht
  rw [hq, length_wordBits, hcopy, List.append_nil] at copy
  obtain ⟨k,hk,run⟩ := AffinePin.Index.decode_runs (wordBits q)
  rw [length_wordBits, TapeWord.value_wordBits] at hk
  rw [TapeWord.value_wordBits] at run
  have decode : (AffinePin.Index.decode.onPorts decodePorts).Runs k mid (prepared s q.val) := by
    apply FiniteRoutine.runs_onPorts_framed _ (by decide) run
    · intro i
      cases i <;> simp [mid, decodePorts, AffinePin.Index.bank, h.marks, h.high, ht]
    · intro i
      cases i <;> simp [prepared, decodePorts, AffinePin.Index.bank, hcopy, h.high, ht]
    · intro i hi
      exact (Function.update_of_ne (Ne.symm (hi .index)) ..).trans
        (Function.update_of_ne (Ne.symm (hi .bits)) ..).symm
  exact ⟨_, by omega, copy.followedBy decode⟩

private theorem pop_marked (s : Stacks Port) (b : Bool) :
    Function.update (marked s b) flag (s flag) = s := by
  simp [marked, Function.update_idem, Function.update_eq_self]

/-- A valid interval passes its bounds check and decodes its length in linear time
in the width and the number of requested words. -/
theorem runs {w : ℕ} {a q c : Word w} {s : Stacks Port} (h : Ready a q c s)
    (legal : q.val ≤ c.val ∧ a.val + q.val ≤ 2^w) :
    ∃ t ≤ 7*q.val+29*w+13, program.Runs t s (prepared s q.val) := by
  obtain ⟨k,hk,run⟩ := load_runs h
  have guard := check_runs h
  rw [decide_eq_true legal] at guard
  have branch := Routine.runs_popCase_true flag (.halt false) (.halt false) load.body
    (s := marked s true) (tail := s flag) (Function.update_self ..)
    (pop_marked s true ▸ run)
  rw [pop_marked] at branch
  exact ⟨_, by omega, guard.followedBy (b := .ofRoutine (Routine.popCase flag (.halt false) (.halt false) load.body)) branch⟩

/-- The invalid branch of the finite table contains a literal rejecting halt. -/
def rejection : program.State := .inr (.inr (.inr (.inl ())))

/-- The rejection occurs inside the routine and survives linking its normal return
to an arbitrary continuation. -/
theorem rejection_code : program.body.code rejection = .halt false := rfl

/-- For an over-cap or out-of-range interval, the guard reaches the rejecting label
after exactly the comparison and one flag pop. No unary expansion is performed. -/
theorem invalid_runs {w : ℕ} {a q c : Word w} {s : Stacks Port} (h : Ready a q c s)
    (bad : ¬ (q.val ≤ c.val ∧ a.val + q.val ≤ 2^w)) :
    StackRuns program.body.standalone (18*w+9) (some program.body.entry) s (some rejection) s := by
  have guard := check_runs h
  rw [decide_eq_false bad] at guard
  let branch := Routine.popCase flag (.halt false) (.halt false) load.body
  have lead := guard.link program.body Sum.inl (some (.inr branch.entry)) (fun _ => rfl)
  let dest : Option Bool → Option program.State
    | none => some (.inr (.inr (.inl ())))
    | some false => some rejection
    | some true => some (.inr (.inr (.inr (.inr load.body.entry))))
  have row : program.body.standalone (some (.inr branch.entry)) = .pop flag dest := by
    change StackOp.pop flag _ = StackOp.pop flag dest
    congr 1
    funext b
    rcases b with _ | (_ | _) <;> rfl
  have step : StackStep program.body.standalone (some (.inr branch.entry)) (marked s false)
      (some rejection) s := by
    simpa only [marked, Function.update_self, List.head?_cons, List.tail_cons, Function.update_idem,
      Function.update_eq_self, dest] using (StackStep.pop (s := marked s false) row)
  exact lead.trans (.cons step (.nil ..))

/-- Invalid inputs halt with no obligation on a subsequent routine. The clock includes
the rejecting instruction as well as the comparison and pop. -/
theorem invalid_allStops {w : ℕ} {a q c : Word w} {s : Stacks Port} (h : Ready a q c s)
    (bad : ¬ (q.val ≤ c.val ∧ a.val + q.val ≤ 2^w)) (cont : ℕ → Stacks Port → Prop) (fuel : ℕ) :
    program.body.AllStops cont (fuel+(18*w+10)) s := by
  have guard := check_runs h
  rw [decide_eq_false bad] at guard
  change (check.body.followedBy _).AllStops _ _ _
  rw [Routine.allStops_followedBy, show fuel+(18*w+10) = (fuel+2)+(18*w+8) by omega,
    guard.allStops_iff]
  change (Routine.popCase flag (.halt false) (.halt false) load.body).AllStops cont (fuel+2) (marked s false)
  simp [Routine.AllStops, Routine.AllStopsFrom, Routine.popCase, marked, Routine.halt,
    Routine.install, StackOp.rename]

end TeamBurstEntry

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSignedControl

/-! # Physical tape controls with signed halts

A finite control may mark any accepting instruction as negative. The literal table records
that sign in the second tape's head at the halt, using the same clock and continuing commands
as the original two-tape interpreter. Distinct branch slots retain their multiplicities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTape

open VPVNP.RAMTape VPVNP.UniversalMachine Turing

variable {Q : Type*} [Fintype Q]

private noncomputable def number (start : Q) : Q ≃ Fin (Fintype.card Q) :=
  (Fintype.equivFin Q).trans (Equiv.swap (Fintype.equivFin Q start)
    ⟨0, Fintype.card_pos_iff.mpr ⟨start⟩⟩)

/-- Encode a signed halt by writing the sign symbol without moving the work head. -/
noncomputable def signedInstruction (start : Q) (negative : Bool) :
    Command Q → Instruction (Fintype.card Q)
  | .halt b => { instruction start (.halt b) with secondSymbol := if negative then 2 else 0 }
  | cmd => instruction start cmd

private noncomputable def encodeRow (start : Q) (neg : Bool) : Choices Q → Branches (Fintype.card Q)
  | .stop => .stop
  | .one a => .one (signedInstruction start neg a)
  | .two a b => .two (signedInstruction start neg a) (signedInstruction start neg b)

/-- Compile the full signed finite control into a literal two-tape program. -/
noncomputable abbrev table (start : Q) (code : Control Q) (neg : Q → Bool) : Program :=
  ⟨Fintype.card Q, List.ofFn fun i : Fin (Fintype.card Q * 9) =>
    let q := (number start).symm ⟨i.val / 9, by omega⟩
    encodeRow start (neg q) (code q ⟨i.val % 9 / 3, by omega⟩ ⟨i.val % 3, by omega⟩),
    List.length_ofFn⟩

private theorem lookup_signed (start : Q) (code : Control Q) (neg : Q → Bool) (q : Q)
    (t u : Tape Symbol) : branches (table start code neg) (running start q t u) =
      encodeRow start (neg q) (code q t.head u.head) := by
  let j := (number start q).val * 9 + t.head.val * 3 + u.head.val
  have hq := (number start q).isLt
  have hx := t.head.isLt
  have hy := u.head.isLt
  have hj : j < Fintype.card Q * 9 := by dsimp [j]; omega
  have hs : (running start q t u).state.val = (number start q).val + 2 := rfl
  unfold branches
  rw [hs, Nat.add_sub_cancel]
  change ((table start code neg).rows[j]?).getD (Branches.stop) = _
  unfold table
  rw [List.getElem?_eq_getElem (by simpa using hj)]
  simp only [Option.getD_some, List.getElem_ofFn]
  have h₁ : (⟨j / 9, by omega⟩ : Fin (Fintype.card Q)) = number start q :=
    Fin.ext (by dsimp [j]; omega)
  have h₂ : (⟨j % 9 / 3, by omega⟩ : Symbol) = t.head := Fin.ext (by dsimp [j]; omega)
  have h₃ : (⟨j % 3, by omega⟩ : Symbol) = u.head := Fin.ext (by dsimp [j]; omega)
  simp [h₁, h₂, h₃]

/-- Signed path count starting in a named state of the literal program. -/
noncomputable def value (start : Q) (code : Control Q) (neg : Q → Bool) (ticks : ℕ)
    (q : Q) (t u : Tape Symbol) : ℤ :=
  signedPaths (table start code neg) ticks (running start q t u)

/-- Contribution of a terminal instruction with its sign. -/
def haltWeight (accept negative : Bool) : ℤ := if accept then if negative then -1 else 1 else 0

/-- Value after carrying out one signed control command. -/
noncomputable def after (start : Q) (code : Control Q) (neg : Q → Bool) (ticks : ℕ)
    (q : Q) (t u : Tape Symbol) : Command Q → ℤ
  | .halt b => haltWeight b (neg q)
  | .next r x d y e => value start code neg ticks r (updateTape t x d) (updateTape u y e)

private theorem signed_advance (start : Q) (code : Control Q) (neg : Q → Bool) (ticks : ℕ)
    (q : Q) (t u : Tape Symbol) (cmd : Command Q) :
    signedPaths (table start code neg) ticks
      (advance (running start q t u) (signedInstruction start (neg q) cmd)) =
      after start code neg ticks q t u cmd := by
  cases cmd with
  | next => rfl
  | halt b =>
    cases b <;> cases hn : neg q <;> cases ticks <;>
      simp [signedPaths, signedInstruction, haltOutput, after, haltWeight, advance, instruction,
        updateTape, Tape.write, hn]

/-- A row in the signed physical table has exactly its prescribed signed sum of continuations. -/
theorem value_step (start : Q) (code : Control Q) (neg : Q → Bool) (ticks : ℕ) (q : Q)
    (t u : Tape Symbol) : value start code neg (ticks + 1) q t u =
      match code q t.head u.head with
      | .stop => 0
      | .one a => after start code neg ticks q t u a
      | .two a b => after start code neg ticks q t u a + after start code neg ticks q t u b := by
  have hs := running_state_ge_two start q t u
  have h1 : (running start q t u).state.val ≠ 1 := by omega
  have h0 : (running start q t u).state.val ≠ 0 := by omega
  unfold value
  rw [signedPaths.eq_def]
  simp only [h1, h0, ↓reduceIte, lookup_signed]
  cases code q t.head u.head <;> simp only [encodeRow, signed_advance]

/-- Deterministic tape runs preserve every subsequent signed contribution. -/
theorem runs_value {code : Control Q} {n q t u q' x y} (h : Runs code n q t u q' x y)
    (start : Q) (neg : Q → Bool) (fuel : ℕ) :
    value start code neg (fuel + n) q t u = value start code neg fuel q' x y := by
  induction h with
  | nil => rfl
  | cons hs _ ih => rw [Nat.add_succ, value_step, hs]; exact ih

end TeamTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSorting

/-!
# Routing the team record sort

In Lemma 7.1 the number of processors need not be a power of two. The next power of two
supplies the block addresses for the XOR sorting schedule. Each extra block belongs to one
of the initial processors. Physical send checks at these owners determine all messages and
recover the sorted array of four-word records, with the empty slots last.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSorting

open VPVNP RAMSort

/-- Power-of-two padding requires strictly fewer than twice the original number of blocks. -/
theorem padding_lt_twice {r : ℕ} (hr : 0 < r) : 2 ^ Nat.clog 2 r < 2 * r := by
  by_cases he : r = 1
  · simp [he]
  · have hpred := Nat.pow_pred_clog_lt_self (b := 2) (by decide) (show 1 < r by omega)
    rw [Nat.pred_eq_sub_one] at hpred
    have hpos := Nat.clog_pos (b := 2) (by decide) (show 1 < r by omega)
    have h : Nat.clog 2 r = (Nat.clog 2 r - 1) + 1 := by omega
    calc
      _ = 2 ^ ((Nat.clog 2 r - 1) + 1) := congrArg (2 ^ ·) h
      _ = 2 ^ (Nat.clog 2 r - 1) * 2 := Nat.pow_succ ..
      _ < 2 * r := by omega

/-- Processor that owns a block. Padding block `r+j` is handled by processor `j`. -/
def owner {r : ℕ} (hr : 0 < r) (v : Fin (2 ^ Nat.clog 2 r)) : Fin r :=
  if hv : v.val < r then ⟨v.val, hv⟩
  else ⟨v.val - r, by have := v.isLt; have := padding_lt_twice hr; omega⟩

/-- The physical blocks that a given processor must replay. -/
abbrev Owned {r : ℕ} (hr : 0 < r) (j : Fin r) :=
  {v : Fin (2 ^ Nat.clog 2 r) // owner hr v = j}

/-- At most one ordinary and one padding block reside at any processor. -/
theorem owned_card_le {r : ℕ} (hr : 0 < r) (j : Fin r) : Fintype.card (Owned hr j) ≤ 2 := by
  let extra (v : Owned hr j) : Bool := decide (r ≤ v.val.val)
  have hinj : Function.Injective extra := by
    intro a b hab
    have ha := congrArg Fin.val a.property
    have hb := congrArg Fin.val b.property
    apply Subtype.ext
    apply Fin.ext
    have hs : r ≤ a.val.val ↔ r ≤ b.val.val := by simpa only [extra, decide_eq_decide] using hab
    by_cases ha' : a.val.val < r
    · have hb' : b.val.val < r := by omega
      simpa only [owner, dite_eq_left ha', dite_eq_left hb'] using ha.trans hb.symm
    · have hb' : ¬ b.val.val < r := by omega
      simp only [owner, dite_eq_right ha', dite_eq_right hb'] at ha hb
      omega
  simpa using Fintype.card_le_of_injective extra hinj

/-- Processor-local send checks for the sort, including each extra block at its owner.
The partner and the layer number are determined by the XOR schedule. -/
def ChecksAt {r : ℕ} (hr : 0 < r) {h : ℕ} {α : Type*} [LinearOrder α]
    (sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → Wires h α)
    (x : ℕ → α) (j : Fin r) : Prop :=
  ∀ v : Owned hr j, checks v.val _ (physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) α sends)
    (block h v.val.val x)

private theorem allChecks_iff {r h : ℕ} (hr : 0 < r) {α : Type*} [LinearOrder α]
    (sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → Wires h α)
    (x : ℕ → α) :
    (∀ j, ChecksAt hr sends x j) ↔
      ∀ v, checks v _ (physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) α sends) (block h v.val x) :=
  ⟨fun hc v => hc (owner hr v) ⟨v, rfl⟩, fun hc _ v => hc v.val⟩

/-- For any positive team size and any input, a unique assignment of sorting link messages
passes every physical processor's checks. -/
theorem existsUnique_sends {r : ℕ} (hr : 0 < r) (h : ℕ) {α : Type*} [LinearOrder α]
    (x : ℕ → α) :
    ∃! sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → Wires h α,
      ∀ j, ChecksAt hr sends x j := by
  exact existsUnique_congr (fun s => (allChecks_iff hr s x).symm) |>.mp
    (existsUnique_physicalFields h (Nat.clog 2 r) x)

/-- The concatenated local replay outputs are exactly the ascending network's output. -/
theorem flatten_replay {r h : ℕ} (hr : 0 < r) {α : Type*} [LinearOrder α]
    (sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → Wires h α)
    (x : ℕ → α) (hc : ∀ j, ChecksAt hr sends x j) :
    (List.ofFn fun v : Fin (2 ^ Nat.clog 2 r) => List.ofFn
      (replay v _ (physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) α sends) (block h v.val x))).flatten =
      List.ofFn (sort (h + Nat.clog 2 r) true (block (h + Nat.clog 2 r) 0 x)) := by
  simp_rw [replay_phases _ x ((allChecks_iff hr sends x).mp hc)]
  rw [flatten_ofFn_blocks, block_runPhases]
  rfl

/-- Testing the neighboring occupied records produced by the local replays recovers precisely
the chronological memory transcript, even for team sizes between successive powers of two. -/
theorem replayCheck_iff_transcript {r h : ℕ} (hr : 0 < r)
    {Word : Type*} [LinearOrder Word] [Zero Word]
    (sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → Wires h (TeamRecords.Slot Word))
    (x : ℕ → TeamRecords.Slot Word) (hc : ∀ j, ChecksAt hr sends x j)
    {es : List (TeamRecords.Access Word)} {rs : List (TeamRecords.Record Word)}
    (he : TeamRecords.Matches es rs) (ht : TeamRecords.Timed es)
    (hp : rs.Perm ((List.ofFn (block (h + Nat.clog 2 r) 0 x)).filterMap TeamRecords.Slot.record)) :
    TeamRecords.NeighborCheck none
      ((List.ofFn fun v : Fin (2 ^ Nat.clog 2 r) => List.ofFn (replay v _
        (physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) _ sends) (block h v.val x))).flatten.filterMap
        TeamRecords.Slot.record) ↔ rs = TeamRecords.transcript (fun _ => 0) es := by
  rw [flatten_replay hr sends x hc]
  exact TeamRecords.sortedCheck_iff_transcript he ht hp

/-- A reserved bit position at a processor, indexed by its local block and its position
in the two successor fields or the send/receive pair of a cross-block layer. The sort
uses five words per padded record (one tag word and four data words). -/
abbrev BitPort {r : ℕ} (hr : 0 < r) (j : Fin r) (e w : ℕ) :=
  Owned hr j × Fin (RAMLayout.width (Nat.clog 2 r) (2 ^ e) w)

/-- Each processor reserves at most twice the per-block routing width, including the
record slots at list boundaries. There are `4 * 2^e` record positions per block. -/
theorem bitPort_card_le {r : ℕ} (hr : 0 < r) (j : Fin r) (e w : ℕ) :
    Fintype.card (BitPort hr j e w) ≤
      112 * 2 ^ e * w * ((4 * 2 ^ e * 2 ^ Nat.clog 2 r).log2) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin]
  have h := Nat.mul_le_mul (owned_card_le hr j) (RAMLayout.width_le (Nat.clog 2 r) e w)
  exact h.trans_eq (by ring)

private theorem siteBits_le {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    Nat.clog 2 r + 1 ≤ TeamScales.logWidth r n := by
  have hdouble : Nat.clog 2 (2 * r) = Nat.clog 2 r + 1 := by
    rw [Nat.clog_of_two_le (by decide) (by omega), show (2 * r + 2 - 1) / 2 = r by omega]
  rw [← hdouble]
  have he : TeamScales.logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold TeamScales.logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  rw [he]
  exact Nat.clog_mono_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hn))

/-- For `H` RAM ticks per processor the padded sort fits in this many incident bit positions,
uniformly in the positive team size. The two initial padding operations are both included. -/
theorem bitPort_card_le_logWidth {r n H : ℕ} (hr : 0 < r) (hn : 0 < n) (hH : 0 < H)
    (j : Fin r) (w : ℕ) :
    Fintype.card (BitPort hr j (Nat.clog 2 H) w) ≤
      192 * H * w * TeamScales.logWidth r n ^ 2 := by
  let L := TeamScales.logWidth r n
  have hd : Nat.clog 2 r + 1 ≤ L := siteBits_le hr hn
  have hl : 1 ≤ L^2 := Nat.one_le_pow _ _ (by omega)
  have hc : (Nat.clog 2 r + 1).choose 2 ≤ L^2 := by
    rw [Nat.choose_two_right, pow_two]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul hd (by omega))
  have hs : 16 * w ≤ 16 * H * w * L^2 :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 16 hH)).trans
      (Nat.le_mul_of_pos_right _ hl)
  have hb := Nat.mul_le_mul
    (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 40 (padding_lt_twice hH).le)) hc
  rw [Fintype.card_prod, Fintype.card_fin, RAMLayout.width_eq]
  calc
    _ ≤ 2 * (16 * H * w * L^2 + 40 * (2*H) * w * L^2) :=
      Nat.mul_le_mul (owned_card_le hr j) (Nat.add_le_add hs hb)
    _ = _ := by dsimp [L]; ring

/-- The actual bit positions for sorter exchanges and list boundaries occupy `o(n)` bits,
uniformly for every team of at most `2^(n^ω)` processors. The exponent `D` specifies the
word length, and one choice of `ω` works for every requested constant factor `c`. -/
theorem eventually_bitPorts (D : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ c : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (r : ℕ) (hr : 0 < r), (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ω) → ∀ j : Fin r,
      c * Fintype.card (BitPort hr j (Nat.clog 2 (TeamScales.block ξ n))
        (TeamScales.logWidth r n ^ D)) ≤ n := by
  obtain ⟨ω, hω, hsmall⟩ := TeamScales.eventually_sorting_links (D + 2) hξ
  refine ⟨ω, hω, fun c => ?_⟩
  filter_upwards [hsmall (c * 192), Filter.eventually_ge_atTop 1] with n hbudget hn
  intro r hr hmax j
  have hH : 0 < TeamScales.block ξ n := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using
      Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n : ℝ)) (show 0 ≤ 1 - ξ / 3 by linarith)
  refine (Nat.mul_le_mul_left c (bitPort_card_le_logWidth hr hn hH j _)).trans ?_
  simpa only [pow_add, Nat.mul_assoc] using hbudget r hr hmax

section BoundaryChecks

open TeamRecords

variable {Word : Type*} [Zero Word]

/-- Predecessor scan on physical slots. A padding slot clears the predecessor. -/
def scanSlots (previous : Option (Record Word)) : List (Slot Word) → Prop
  | [] => True
  | ⟨none⟩ :: rest => scanSlots none rest
  | ⟨some r⟩ :: rest => NeighborCheck previous [r] ∧ scanSlots (some r) rest

private theorem scan_append (xs ys : List (Slot Word)) (previous : Option (Record Word)) :
    scanSlots previous (xs ++ ys) ↔
      scanSlots previous xs ∧ scanSlots ((xs.getLast?.map Slot.record).getD previous) ys := by
  induction xs generalizing previous with
  | nil => simp [scanSlots]
  | cons s ss ih =>
    rcases s with ⟨_ | r⟩ <;> rw [List.cons_append, scanSlots, scanSlots, ih] <;>
      simp [List.getLast?_cons, and_assoc]

private theorem scan_sorted [LinearOrder Word] (xs : List (Slot Word))
    (hs : xs.Pairwise (· ≤ ·)) (previous : Option (Record Word)) :
    scanSlots previous xs ↔ NeighborCheck previous (xs.filterMap Slot.record) := by
  induction xs generalizing previous with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp hs
    rcases s with ⟨_ | r⟩
    · have hempty : ss.filterMap Slot.record = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro r hr
        obtain ⟨⟨t⟩, ht, hrec⟩ := List.mem_filterMap.mp hr
        change t = some r at hrec
        subst t
        have bad := hh ⟨some r⟩ ht
        change Slot.code ⟨none⟩ ≤ Slot.code ⟨some r⟩ at bad
        exact (WithTop.coe_lt_top (toLex (toLex (r.address, r.tick), toLex (r.before, r.after)))).not_ge bad
      rw [scanSlots, ih ht, List.filterMap_cons_none (by rfl), hempty]
      rfl
    · simp [scanSlots, NeighborCheck, ih ht]

/-- One shared predecessor record on each boundary between successive sorted blocks. -/
abbrev Boundary (S : ℕ) (Word : Type*) := Fin (S - 1) → Option (Record Word)

omit [Zero Word] in
private def receive {S : ℕ} (initial : Option (Record Word)) (sent : Boundary S Word) :
    Fin S → Option (Record Word)
  | ⟨0, _⟩ => initial
  | ⟨k + 1, _⟩ => sent ⟨k, by omega⟩

omit [Zero Word] in
private def endSlot {B : ℕ} (hB : 0 < B) (row : Fin B → Slot Word) : Option (Record Word) :=
  (row ⟨B - 1, by omega⟩).record

omit [Zero Word] in
private def boundaryMessages {S B : ℕ} (hB : 0 < B)
    (rows : Fin S → Fin B → Slot Word) : Boundary S Word :=
  fun i => endSlot hB (rows ⟨i.val, by have := i.isLt; omega⟩)

/-- Each local validator checks the physical final slot sent to its successor, and scans
its own slots using the incoming predecessor. At the first block the predecessor is empty. -/
def BoundaryAt {S B : ℕ} (hB : 0 < B) (sent : Boundary S Word)
    (v : Fin S) (row : Fin B → Slot Word) : Prop :=
  scanSlots (receive none sent v) (List.ofFn row) ∧
    ∀ hv : v.val + 1 < S, sent ⟨v.val, by omega⟩ = endSlot hB row

private theorem scanRows {S B : ℕ} (hB : 0 < B) (rows : Fin S → Fin B → Slot Word)
    (previous : Option (Record Word)) :
    scanSlots previous (List.ofFn fun v => List.ofFn (rows v)).flatten ↔
      ∀ v, scanSlots (receive previous (boundaryMessages hB rows) v) (List.ofFn (rows v)) := by
  induction S generalizing previous with
  | zero => simp [scanSlots]
  | succ S ih =>
    let tail := fun v : Fin S => rows v.succ
    have hl : ((List.ofFn (rows 0)).getLast?.map Slot.record).getD previous =
        endSlot hB (rows 0) := by
      have hne : List.ofFn (rows 0) ≠ [] := mt List.ofFn_eq_nil_iff.mp hB.ne'
      rw [List.getLast?_eq_some_getLast hne, List.getLast_ofFn]
      rfl
    rw [List.ofFn_succ, List.flatten_cons, scan_append, hl, ih tail, Fin.forall_fin_succ]
    refine and_congr Iff.rfl (forall_congr' fun v => ?_)
    rcases v with ⟨k, hk⟩
    cases k <;> rfl

private theorem boundaryAt_iff {S B : ℕ} (hB : 0 < B) (rows : Fin S → Fin B → Slot Word)
    (sent : Boundary S Word) :
    (∀ v, BoundaryAt hB sent v (rows v)) ↔
      sent = boundaryMessages hB rows ∧ scanSlots none (List.ofFn fun v => List.ofFn (rows v)).flatten := by
  constructor
  · intro hc
    have he : sent = boundaryMessages hB rows := by
      funext i
      have hi := i.isLt
      exact (hc ⟨i.val, by omega⟩).2 (show i.val + 1 < S by omega)
    subst sent
    exact ⟨rfl, (scanRows hB rows none).mpr fun v => (hc v).1⟩
  · rintro ⟨rfl, hc⟩ v
    exact ⟨(scanRows hB rows none).mp hc v, fun _ => rfl⟩

/-- All locally accepted boundary assignments on the same blocks agree, since each
interior outgoing field is checked against its sender's final physical slot. -/
theorem boundary_ext {S B : ℕ} (hB : 0 < B) (rows : Fin S → Fin B → Slot Word)
    {sent other : Boundary S Word} (hs : ∀ v, BoundaryAt hB sent v (rows v))
    (ho : ∀ v, BoundaryAt hB other v (rows v)) : sent = other :=
  ((boundaryAt_iff hB rows sent).mp hs).1.trans ((boundaryAt_iff hB rows other).mp ho).1.symm

/-- A single boundary-record assignment passes all local checks exactly when the
claimed chronological records agree with actual RAM execution. This also covers the
singleton team whose sole block has no outgoing predecessor field. -/
theorem existsUnique_boundary_iff_transcript {r h : ℕ} (hr : 0 < r) [LinearOrder Word]
    (sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → Wires h (Slot Word))
    (x : ℕ → Slot Word) (hc : ∀ j, ChecksAt hr sends x j)
    {es : List (Access Word)} {rs : List (Record Word)}
    (he : Matches es rs) (ht : Timed es)
    (hp : rs.Perm ((List.ofFn (block (h + Nat.clog 2 r) 0 x)).filterMap Slot.record)) :
    (∃! sent : Boundary (2 ^ Nat.clog 2 r) Word, ∀ j, ∀ v : Owned hr j,
      BoundaryAt (Nat.two_pow_pos h) sent v.val (replay v.val _
        (physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) _ sends) (block h v.val.val x))) ↔
      rs = transcript (fun _ => 0) es := by
  let rows := fun v : Fin (2 ^ Nat.clog 2 r) => replay v _
    (physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) _ sends) (block h v.val x)
  let flat := (List.ofFn fun v => List.ofFn (rows v)).flatten
  have sorted : flat.Pairwise (· ≤ ·) := by
    dsimp only [flat, rows]
    rw [flatten_replay hr sends x hc]
    exact List.pairwise_ofFn.mpr fun _ _ hij => sort_monotone _ _ hij.le
  have hscan : scanSlots none flat ↔ rs = transcript (fun _ => 0) es :=
    (scan_sorted flat sorted none).trans (replayCheck_iff_transcript hr sends x hc he ht hp)
  have checksIff (sent : Boundary (2 ^ Nat.clog 2 r) Word) :
      (∀ j, ∀ v : Owned hr j, BoundaryAt (Nat.two_pow_pos h) sent v.val (rows v.val)) ↔
        sent = boundaryMessages (Nat.two_pow_pos h) rows ∧ scanSlots none flat :=
    (show (∀ j, ∀ v : Owned hr j, BoundaryAt (Nat.two_pow_pos h) sent v.val (rows v.val)) ↔
        ∀ v, BoundaryAt (Nat.two_pow_pos h) sent v (rows v) from
      ⟨fun hv v => hv (owner hr v) ⟨v, rfl⟩, fun hv _ v => hv v.val⟩).trans (boundaryAt_iff ..)
  constructor
  · rintro ⟨sent, hs, _⟩
    exact hscan.mp ((checksIff sent).mp hs).2
  · intro hactual
    exact ⟨boundaryMessages _ rows, (checksIff _).mpr ⟨rfl, hscan.mpr hactual⟩,
      fun sent hs => ((checksIff sent).mp hs).1⟩

end BoundaryChecks

end TeamSorting

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamTapeHandoffCodec

/-!
# Physical decoding and serialization of a team successor frame

The status occupies one bit. The finite register count fixes the field order
in the control table. A reusable unary width stack delimits each field, so the
same table handles every word width. Both routines leave the following link
data at the indicated suffix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff.Codec

open VPVNP RAMTape BurstRAM

/-- Physical link, unary word width, scratch space, status and individual word stacks. -/
inductive Port (k : ℕ) where
  | wire | width | tmp | tag | field (i : Fin (k + 2))
  deriving DecidableEq, Fintype

variable {w k : ℕ}

private theorem words_length (f : Frame w k) : f.words.length = k + 2 := by
  cases f <;> simp [Frame.words]

/-- The word held on an individual field stack after decoding. -/
def fields (f : Frame w k) (i : Fin (k + 2)) : List Bool :=
  wordBits (f.words.get (Fin.cast (words_length f).symm i))

theorem fields_length (f : Frame w k) (i : Fin (k + 2)) : (fields f i).length = w :=
  length_wordBits _

theorem fields_flatten (f : Frame w k) :
    (List.ofFn (fields f)).flatten = f.words.flatMap wordBits := by
  have h := List.ofFn_congr (words_length f) (fun i => wordBits (f.words.get i))
  unfold fields
  rw [← h, List.ofFn_comp', List.ofFn_get, List.flatMap_def]

/-- The wire before decoding, with the unary width and empty destination stacks. -/
def incoming (k w : ℕ) (raw : List Bool) : Stacks (Port k)
  | .wire => raw
  | .width => List.replicate w true
  | _ => []

/-- Physical status and words of a frame, with subsequent wire bits ready to read. -/
def bank (f : Frame w k) (suffix : List Bool) : Stacks (Port k)
  | .wire => suffix
  | .width => List.replicate w true
  | .tmp => []
  | .tag => [f.halted]
  | .field i => fields f i

private def wordPorts (i : Fin (k + 2)) : SuccessorFields.WordPort → Port k
  | .input => .wire
  | .width => .width
  | .tmp => .tmp
  | .out => .field i

private theorem wordPorts_injective (i : Fin (k + 2)) : Function.Injective (wordPorts i) := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

private def readWord (i : Fin (k + 2)) : FiniteRoutine (Port k) :=
  .ofStackCode SuccessorFields.wordCode (wordPorts i) .collect (fun q => decide (q = .done))

private theorem readWord_runs (i : Fin (k + 2)) (s : Stacks (Port k)) (data tail : List Bool)
    (hin : s .wire = data ++ tail) (hw : s .width = List.replicate data.length true)
    (ht : s .tmp = []) : (readWord i).Runs (6 * data.length + 2) s
      (Function.update (Function.update s .wire tail) (.field i) (data ++ s (.field i))) := by
  let small := s ∘ wordPorts i
  apply FiniteRoutine.runs_ofStackCode_framed (wordPorts_injective i)
    (src := SuccessorFields.wordCode) (normal := fun q => decide (q = .done))
    (entry := .collect) (exit := .done) rfl rfl
    (fun q h => by obtain rfl := of_decide_eq_true h; rfl)
    (SuccessorFields.word_runs small data tail hin hw ht) (fun _ => rfl)
  · intro j
    cases j <;> simp [wordPorts, small]
  · intro j hj
    have hi : j ≠ .wire := Ne.symm (hj .input)
    have ho : j ≠ .field i := Ne.symm (hj .out)
    simp [hi, ho]

private def readWords : List (Fin (k + 2)) → FiniteRoutine (Port k)
  | [] => .ret
  | i :: is => (readWord i).followedBy (readWords is)

private def afterRead (s : Stacks (Port k)) (data : Fin (k + 2) → List Bool)
    (is : List (Fin (k + 2))) (tail : List Bool) : Stacks (Port k)
  | .wire => tail
  | .field i => if i ∈ is then data i ++ s (.field i) else s (.field i)
  | p => s p

private theorem readWords_runs (data : Fin (k + 2) → List Bool) (hdata : ∀ i, (data i).length = w)
    (is : List (Fin (k + 2))) (hd : is.Nodup) (s : Stacks (Port k)) (tail : List Bool)
    (hin : s .wire = is.flatMap data ++ tail) (hw : s .width = List.replicate w true)
    (ht : s .tmp = []) :
    (readWords is).Runs (is.length * (6 * w + 2) + 1) s (afterRead s data is tail) := by
  induction is generalizing s with
  | nil =>
    have he : afterRead s data [] tail = s := by
      funext p
      cases p <;> simp_all [afterRead]
    rw [he, List.length_nil, Nat.zero_mul, Nat.zero_add]
    exact Routine.runs_ret s
  | cons i is ih =>
    let rest := is.flatMap data ++ tail
    let mid := Function.update (Function.update s .wire rest) (.field i) (data i ++ s (.field i))
    have first : (readWord i).Runs (6 * w + 2) s mid := by
      rw [← hdata i]
      exact readWord_runs i s (data i) rest (by simpa [rest, List.append_assoc] using hin)
        (by simpa [hdata] using hw) ht
    obtain ⟨hni, hdis⟩ := List.nodup_cons.mp hd
    have last := ih hdis mid (by simp [mid, rest])
      (by simpa [mid] using hw) (by simpa [mid] using ht)
    have he : afterRead mid data is tail = afterRead s data (i :: is) tail := by
      funext p
      cases p with
      | field j => by_cases hj : j = i <;> simp_all [afterRead, mid]
      | wire | tag | width | tmp => simp [afterRead, mid]
    rw [he] at last
    rw [List.length_cons, Nat.add_mul, Nat.one_mul,
      show is.length * (6 * w + 2) + (6 * w + 2) + 1 =
        (6 * w + 2) + (is.length * (6 * w + 2) + 1) by omega]
    exact first.followedBy last

private def readTag (k : ℕ) : FiniteRoutine (Port k) :=
  .ofRoutine (Routine.popCase .wire (Routine.halt false)
    (Routine.push .tag false) (Routine.push .tag true))

private theorem readTag_runs (b : Bool) (s : Stacks (Port k)) (tail : List Bool)
    (hin : s .wire = b :: tail) :
    (readTag k).Runs 2 s (Function.update (Function.update s .wire tail) .tag (b :: s .tag)) := by
  have push := Routine.runs_push (.tag : Port k) b (Function.update s .wire tail)
  simp only [Function.update_of_ne (show (Port.tag : Port k) ≠ .wire by simp)] at push
  cases b with
  | false => exact Routine.runs_popCase_false _ _ _ _ hin push
  | true => exact Routine.runs_popCase_true _ _ _ _ hin push

/-- Pop the status and then the fixed number of word fields. A missing tag or
premature end in a word reaches a rejecting halt. -/
def decode (k : ℕ) : FiniteRoutine (Port k) :=
  (readTag k).followedBy (readWords (List.finRange (k + 2)))

private theorem field_order (f : Frame w k) :
    (List.finRange (k + 2)).flatMap (fields f) = f.words.flatMap wordBits := by
  rw [List.flatMap_def, ← List.ofFn_eq_map, fields_flatten]

/-- Decode the actual checked link bits, including canonical zero PC and
registers for a halted predecessor. The width stack is restored even at width zero. -/
theorem decode_runs (f : Frame w k) (suffix : List Bool) :
    (decode k).Runs ((k + 2) * (6 * w + 2) + 3)
      (incoming k w (f.bits ++ suffix)) (bank f suffix) := by
  let raw := incoming k w (f.bits ++ suffix)
  let tail := f.words.flatMap wordBits ++ suffix
  let mid := Function.update (Function.update raw .wire tail) .tag [f.halted]
  have first : (readTag k).Runs 2 raw mid := readTag_runs f.halted raw tail rfl
  have last := readWords_runs (fields f) (fields_length f) (List.finRange (k + 2))
    (List.nodup_finRange _) mid suffix (by simp [mid, tail, field_order])
    (by simp [mid, raw, incoming]) (by simp [mid, raw, incoming])
  have he : afterRead mid (fields f) (List.finRange (k + 2)) suffix = bank f suffix := by
    funext p
    cases p <;> simp [afterRead, bank, mid, raw, incoming]
  rw [he, List.length_finRange] at last
  rw [show (k + 2) * (6 * w + 2) + 3 = 2 + ((k + 2) * (6 * w + 2) + 1) by omega]
  exact first.followedBy last

private def prependWords : List (Fin (k + 2)) → FiniteRoutine (Port k)
  | [] => .ret
  | i :: is => (prependWords is).followedBy (SuccessorFields.prependCopy (.field i) .wire .tmp)

private theorem prependWords_runs (is : List (Fin (k + 2))) (s : Stacks (Port k))
    (ht : s .tmp = []) (hw : ∀ i, (s (.field i)).length = w) :
    (prependWords is).Runs (is.length * (5 * w + 2) + 1) s
      (Function.update s .wire (is.flatMap (fun i => s (.field i)) ++ s .wire)) := by
  induction is with
  | nil =>
    simp only [prependWords, List.length_nil, Nat.zero_mul, Nat.zero_add, List.flatMap_nil,
      List.nil_append, Function.update_eq_self]
    exact Routine.runs_ret s
  | cons i is ih =>
    let tail := is.flatMap (fun j => s (.field j)) ++ s .wire
    let mid := Function.update s .wire tail
    have first : (prependWords is).Runs (is.length * (5 * w + 2) + 1) s mid := ih
    have last := SuccessorFields.prependCopy_runs (Port.field i) .wire .tmp
      (by simp) (by simp) (by simp) mid (by simpa [mid] using ht)
    simp only [mid, Function.update_of_ne (show Port.field i ≠ .wire by simp), hw,
      Function.update_self, Function.update_idem] at last
    rw [List.length_cons, Nat.add_mul, Nat.one_mul,
      show is.length * (5 * w + 2) + (5 * w + 2) + 1 =
        is.length * (5 * w + 2) + 1 + (5 * w + 2) by omega]
    simp only [List.flatMap_cons, List.append_assoc]
    exact first.followedBy last

/-- Restore each source field while serializing onto the outgoing link, then prepend the status. -/
def serialize (k : ℕ) : FiniteRoutine (Port k) :=
  (prependWords (List.finRange (k + 2))).followedBy (SuccessorFields.prependCopy .tag .wire .tmp)

/-- The outgoing wire contains the canonical successor frame followed by its original suffix. -/
theorem serialize_runs (f : Frame w k) (suffix : List Bool) :
    (serialize k).Runs ((k + 2) * (5 * w + 2) + 8) (bank f suffix)
      (Function.update (bank f suffix) .wire (f.bits ++ suffix)) := by
  let mid := Function.update (bank f suffix) .wire (f.words.flatMap wordBits ++ suffix)
  have first : (prependWords (List.finRange (k + 2))).Runs
      ((k + 2) * (5 * w + 2) + 1) (bank f suffix) mid := by
    simpa only [List.length_finRange, bank, field_order, mid] using
      prependWords_runs (List.finRange (k + 2)) (bank f suffix) rfl (fields_length f)
  have last := SuccessorFields.prependCopy_runs (Port.tag : Port k) .wire .tmp
    (by simp) (by simp) (by simp) mid (by simp [mid, bank])
  simpa [serialize, mid, bank, Frame.bits, Nat.add_assoc] using first.followedBy last

end TeamTapeHandoff.Codec

end BorderVNP
end Computability
end OAI

end
