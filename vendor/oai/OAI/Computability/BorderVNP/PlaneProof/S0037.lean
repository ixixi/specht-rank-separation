module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0025
public import Mathlib.Tactic.FinCases
public import OAI.Computability.VPVNP.RAMTapeSuccessorRecord
public import OAI.Computability.BorderVNP.PlaneProof.S0026
public import OAI.Computability.BorderVNP.PlaneProof.S0013
public import OAI.Computability.VPVNP.RAMSerialization
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.Finset.Card
public import OAI.Computability.BorderVNP.PlaneProof.S0015
public import OAI.Computability.VPVNP.LiveHeaderBits
public import Mathlib.Algebra.BigOperators.Fin
public import OAI.Computability.BorderVNP.PlaneProof.S0027
public import OAI.Computability.BorderVNP.PlaneProof.S0016

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamTapeInputEmitRecord

/-! # Building the two physical slots for a time-zero team input word -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit

open VPVNP BurstRAM RAMTape RAMSerialization
open BurstRAM (wordBits)

/-- Width-limited integer written as one tape word. -/
abbrev word (w a : ℕ) : Word w := Fin.ofNat (2^w) a

/-- Physical read or write half of the initialization of one input bit. -/
def half (w a : ℕ) (b phase : Bool) : WordRecord w :=
  ⟨if phase then .write else .read, word w a, word w (phase && b).toNat, 0,
    word w (2*a+phase.toNat)⟩

/-- The corresponding four-word probe, before expansion into two ordered slots. -/
def probe (w a : ℕ) (b : Bool) : TeamRecords.Record (Word w) :=
  ⟨a, 0, 0, word w b.toNat⟩

/-- Both serialized halves are the physical representation of the time-zero probe. -/
theorem halves_eq_wordPair (w a : ℕ) (b : Bool) (h : 2*a+1 < 2^w) :
    [half w a b false, half w a b true] = TeamTapeSorting.wordPair (probe w a b)
      (show TeamTapeSorting.ProbeFits (probe w a b) from ⟨h, Nat.two_pow_pos w⟩) := by
  simp only [TeamTapeSorting.wordPair, List.cons.injEq, and_true]
  constructor <;> apply WordRecord.record_injective <;>
    simp [WordRecord.ofRecord, WordRecord.record, half, word, probe, TeamRecords.inputRecord, TeamRecords.outputRecord,
      Nat.mod_eq_of_lt (show a < 2^w by omega),
      Nat.mod_eq_of_lt (show 2*a < 2^w by omega), Nat.mod_eq_of_lt h]

/-- The five field computations in their physical serialization order. -/
def fieldOp (phase b : Bool) : Fin 5 → Op :=
  ![.literal (if phase then 3 else 2), .copy, .literal (phase && b).toNat, .literal 0, .double phase]

private theorem field_value {w a : ℕ} (hw : 2 ≤ w) (ha : a < 2^w) (phase b : Bool) (j : Fin 5) :
    word w ((fieldOp phase b j).eval (word w a).val) =
      (recordFormat hw).words (some (half w a b phase)) j := by
  have small : 4 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  fin_cases j <;> cases phase <;> apply Fin.ext <;>
    first | rfl | (change (_ % (2^w)) = _; simp [fieldOp, Op.eval, word, half,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show 2 < 2^w by omega),
      Nat.mod_eq_of_lt (show 3 < 2^w by omega), recordFormat] <;> rfl)

/-- Between emissions the cursor and unread bits remain in their own ports; staged words
are bounded in length, and the buffer contains precisely the indicated record prefix. -/
structure Ready {w : ℕ} (hw : 2 ≤ w) (H a : ℕ) (bs : List Bool)
    (rs : List (WordRecord w)) (s : Stacks Port) : Prop where
  bits : s .bits = bs
  cursor : s .cursor = BurstRAM.wordBits (word w a)
  buffer : RecordBuffer.Holds hw H rs (s ∘ Port.buffer)
  fields : ∀ j, (s (.buffer (.field j))).length ≤ w

variable {w H a : ℕ} {hw : 2 ≤ w} {bs : List Bool} {rs : List (WordRecord w)} {s : Stacks Port}

private theorem updateField (ready : Ready hw H a bs rs s) (j : Fin 5) (z : Word w) :
    Ready hw H a bs rs (Function.update s (.buffer (.field j)) (BurstRAM.wordBits z)) := by
  refine ⟨by simpa using ready.bits, by simpa using ready.cursor, ?_, ?_⟩
  · rcases ready.buffer with ⟨h1,h2,h3,h4,h5,h6⟩
    exact ⟨h1, by simpa using h2, by simpa using h3, by simpa using h4,
      by simpa using h5, by simpa using h6⟩
  · intro i
    by_cases hij : i = j
    · subst i; simp
    · simpa [hij] using ready.fields i

private def stage (phase b : Bool) : List (Fin 5) → FiniteRoutine Port
  | [] => .ret
  | j :: js => (load (.stage j) (fieldOp phase b j)).followedBy (stage phase b js)

private theorem stage_runs (ready : Ready hw H a bs rs s) (ha : a < 2^w) (phase b : Bool)
    (js : List (Fin 5)) :
    ∃ t out, t ≤ js.length*(8*w+3)+1 ∧ (stage phase b js).Runs t s out ∧
      Ready hw H a bs rs out ∧
      ∀ j, out (.buffer (.field j)) =
        if j ∈ js then BurstRAM.wordBits ((recordFormat hw).words (some (half w a b phase)) j)
        else s (.buffer (.field j)) := by
  induction js generalizing s with
  | nil => exact ⟨1,s,by simp,Routine.runs_ret s,ready,by simp⟩
  | cons j js ih =>
    let z := (recordFormat hw).words (some (half w a b phase)) j
    let mid := Function.update s (.buffer (.field j)) (BurstRAM.wordBits z)
    have run := load_runs (.stage j) (fieldOp phase b j) s (word w a) ready.cursor
      ready.buffer.scratch ready.buffer.output
    simp only [Move.dst, field_value hw ha] at run
    obtain ⟨t,out,ht,hr,hs,hf⟩ := ih (s := mid) (updateField ready j z)
    refine ⟨_, out, ?_, run.followedBy hr, hs, ?_⟩
    · rw [List.length_cons, Nat.succ_mul js.length (8*w+3)]; have := ready.fields j; omega
    · intro i
      rw [hf]
      by_cases hi : i ∈ js <;> by_cases hj : i = j <;> simp_all [mid,z]

/-- Stage a complete five-word slot, then append it to the physical reverse buffer. -/
def emitHalf (phase b : Bool) : FiniteRoutine Port :=
  (stage phase b (List.finRange 5)).followedBy (RecordBuffer.appendRecord.onPorts Port.buffer)

/-- Emission restores the address and consumes exactly one free slot. Field one keeps the
address available to the subsequent increment even after the final write. -/
theorem emitHalf_runs (ready : Ready hw H a bs rs s) (ha : a < 2^w)
    (free : rs.length < 4*H) (phase b : Bool) :
    ∃ t out, t ≤ 65*w+28 ∧ (emitHalf phase b).Runs t s out ∧
      Ready hw H a bs (rs ++ [half w a b phase]) out ∧
      out (.buffer (.field 1)) = BurstRAM.wordBits (word w a) := by
  obtain ⟨t,mid,ht,hr,hm,hfields⟩ := stage_runs ready ha phase b (List.finRange 5)
  let r := half w a b phase
  have hf (j : Fin 5) : mid (.buffer (.field j)) = BurstRAM.wordBits ((recordFormat hw).words (some r) j) :=
    by simpa only [List.mem_finRange, ite_true] using hfields j
  obtain ⟨em, holds⟩ := hm.buffer.emit free r hf
  let small := RecordBuffer.emitted (mid ∘ Port.buffer) (List.replicate (4*H-(rs.length+1)) true)
    (List.ofFn ((recordFormat hw).encode (some r)))
  let out := installStacks Port.buffer mid small
  have hu (k : RecordBuffer.Port) : out (.buffer k) = small k := installStacks_at (fun _ _ he => Port.buffer.inj he) ..
  have ho {k : Port} (hk : ∀ p, Port.buffer p ≠ k) : out k = mid k := installStacks_outside _ _ hk
  have he : (RecordBuffer.appendRecord.onPorts Port.buffer).Runs (25*w+12) mid out := by
    exact RecordBuffer.appendRecord.runs_onPorts_framed (fun _ _ he => Port.buffer.inj he) em (fun _ => rfl) hu
      (fun _ hk => ho hk)
  refine ⟨_,out,?_,hr.followedBy he,?_,?_⟩
  · rw [List.length_finRange] at ht; omega
  · refine ⟨(ho (by simp)).trans hm.bits, (ho (by simp)).trans hm.cursor, ?_, ?_⟩
    · have eq : out ∘ Port.buffer = small := funext hu
      rw [eq]
      exact holds
    · intro j
      rw [hu]
      simpa [small, RecordBuffer.emitted] using hm.fields j
  · rw [hu]
    simpa [small, RecordBuffer.emitted, r, recordFormat, half] using hf 1

end TeamTapeInputEmit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamTapeSortingGuard

/-! # Named-stack canonicality checks on the two boundary records

Before running the existing complete sort/scan, the processor copies each five-word
boundary payload to the physical comparator's two operand stacks. Its equality verifier
then checks every word against the canonical record format, retaining the verdict on the
same flag stack inspected by the terminal pass. Every copy and scan is timed on arbitrary
input bits, including malformed tags and nonzero padding.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting

open VPVNP BurstRAM RAMTape RAMBoundary SuccessorFields

/-- Physical named ports for the boundary guards and the sorting/terminal routine. -/
abbrev Port := Sorter.Port ⊕ SitePost.Port

/-- Decidable equality on the two sets of named ports. -/
@[implicit_reducible] def portDecidableEq : DecidableEq Port :=
  @instDecidableEqSum Sorter.Port SitePost.Port inferInstance inferInstance

attribute [local instance] portDecidableEq

private def guardPort : Sorter.Port → Port
  | .valid => .inr SitePost.flagPort
  | k => .inl k

private theorem guardPort_inj : Function.Injective guardPort := by
  intro i j he
  cases i <;> cases j <;> simp_all [guardPort]

/-- Copy one five-word field to both operand stacks, then use the fixed raw equality verifier. -/
def checkBoundary (src : SitePost.Port) : FiniteRoutine Port :=
  (prependCopy (.inr src) (.inl .left) (.inl .tmp)).followedBy
    ((prependCopy (.inr src) (.inl .right) (.inl .tmp)).followedBy (Sorter.verify.onPorts guardPort))

/-- Stage the unary word width and check both physical boundary fields. -/
def guard : FiniteRoutine Port :=
  (prependCopy (.inr SitePost.widthPort) (.inl .width) (.inl .tmp)).followedBy
    ((checkBoundary SitePost.previousPort).followedBy (checkBoundary SitePost.sentPort))

/-- Complete named-stack checker. The post-pass consumes the canonicality flags. -/
def program : FiniteRoutine Port :=
  guard.followedBy (SitePost.complete.onPorts Sum.inr)

/-- At entry the original data occupies the post-pass ports and all auxiliary ports are empty. -/
def inputBank (p : Stacks SitePost.Port) : Stacks Port := Sum.elim (fun _ => []) p

private def bank (p : Stacks SitePost.Port) (w : ℕ) (left right : List Bool) : Stacks Port
  | .inr k => p k
  | .inl .left => left
  | .inl .right => right
  | .inl .width => List.replicate w true
  | .inl _ => []

private theorem checkBoundary_runs {w : ℕ} (src : SitePost.Port) (a : RawSlot w)
    (p : Stacks SitePost.Port) (ha : p src = Boundary.recordBytes a) :
    (checkBoundary src).Runs (100*w+22) (bank p w [] [])
      (bank (Function.update p SitePost.flagPort (Sorter.verifyOK a a :: p SitePost.flagPort)) w [] []) := by
  let bs := Boundary.recordBytes a
  have copyLeft : (prependCopy (.inr src) (.inl .left) (.inl .tmp)).Runs (25*w+2)
      (bank p w [] []) (bank p w bs []) := by
    have h := prependCopy_runs (K := Port) (.inr src) (.inl .left) (.inl .tmp)
      (by simp) (by simp) (by decide) (bank p w [] []) rfl
    rw [show bank p w [] [] (.inr src) = bs from ha, Boundary.length_recordBytes] at h
    convert h using 1
    · omega
    · funext k
      rcases k with k | k
      · cases k <;> simp [bank, Function.update]
      · simp [bank, Function.update]
  have copyRight : (prependCopy (.inr src) (.inl .right) (.inl .tmp)).Runs (25*w+2)
      (bank p w bs []) (bank p w bs bs) := by
    have h := prependCopy_runs (.inr src : Port) (.inl .right) (.inl .tmp)
      (by simp) (by simp) (by decide) (bank p w bs []) rfl
    rw [show bank p w bs [] (.inr src) = bs from ha, Boundary.length_recordBytes] at h
    convert h using 1
    · omega
    · funext k
      rcases k with k | k
      · cases k <;> simp [bank, Function.update]
      · simp [bank, Function.update]
  let z : Sorter.Bank := ⟨[],[],[],[],[],[],[],[],p SitePost.flagPort⟩
  let q := Function.update p SitePost.flagPort (Sorter.verifyOK a a :: p SitePost.flagPort)
  have verify : (Sorter.verify.onPorts guardPort).Runs (50*w+18) (bank p w bs bs) (bank q w [] []) := by
    apply Sorter.verify.runs_onPorts_framed guardPort_inj (Sorter.verify_runs a a z)
    · intro k; cases k <;> first | rfl | simp [bank, guardPort, Sorter.ready, Sorter.Bank.stacks, bs, z]
    · intro k; cases k <;> rfl
    · intro k hk
      rcases k with k | k
      · cases k <;> first | rfl | exact (hk .left rfl).elim | exact (hk .right rfl).elim
      · exact Function.update_of_ne (fun e => hk .valid (congrArg Sum.inr e.symm)) ..
  simpa only [checkBoundary, show 25*w+2+(25*w+2+(50*w+18)) = 100*w+22 by omega]
    using copyLeft.followedBy (copyRight.followedBy verify)

private theorem initWidth_runs (p : Stacks SitePost.Port) (w : ℕ)
    (hw : p SitePost.widthPort = List.replicate w true) :
    (prependCopy (.inr SitePost.widthPort) (.inl .width) (.inl .tmp)).Runs (5*w+2)
      (inputBank p) (bank p w [] []) := by
  have h := prependCopy_runs (.inr SitePost.widthPort : Port) (.inl .width) (.inl .tmp)
    (by decide) (by decide) (by decide) (inputBank p) rfl
  rw [show inputBank p (.inr SitePost.widthPort) = List.replicate w true from hw, List.length_replicate] at h
  convert h using 1
  funext k
  rcases k with k | k
  · cases k <;> simp [bank, inputBank, Function.update]
  · simp [bank, inputBank, Function.update]

private theorem replaceFlags {h d w : ℕ} (v : Word d) (prev sent : RawSlot w)
    (x : SortReplay.State h w) (tail flags : List Bool) :
    Function.update (SitePost.prestate v prev sent x tail) SitePost.flagPort flags =
      SitePost.prestate v prev sent (x.1, flags) tail := by
  simp only [SitePost.prestate_eq_raw]
  funext p
  rcases p with (c | (((r|e)|o)|u)) | extra
  · cases c <;> rfl
  · cases r <;> rfl
  · cases e <;> rfl
  · cases o <;> rfl
  · cases u; rfl
  · cases extra <;> rfl

/-- Both checks read the actual retained edge records and return before sorting,
contributing a verdict bit each. No well-formedness premise is needed. -/
theorem guard_runs {h d w : ℕ} (v : Word d) (prev sent : RawSlot w)
    (x : SortReplay.State h w) (tail : List Bool) :
    let flags := Sorter.verifyOK sent sent :: Sorter.verifyOK prev prev :: x.2
    ∃ out, guard.Runs (205*w+46) (inputBank (SitePost.prestate v prev sent x tail)) out ∧
      out ∘ Sum.inr = SitePost.prestate v prev sent (x.1, flags) tail := by
  let p := SitePost.prestate v prev sent x tail
  let q := Function.update p SitePost.flagPort (Sorter.verifyOK prev prev :: p SitePost.flagPort)
  let z := Function.update q SitePost.flagPort (Sorter.verifyOK sent sent :: q SitePost.flagPort)
  have a := initWidth_runs p w rfl
  have b := checkBoundary_runs SitePost.previousPort prev p rfl
  have c := checkBoundary_runs SitePost.sentPort sent q rfl
  refine ⟨bank z w [] [], ?_, ?_⟩
  · simpa only [guard, show 5*w+2+(100*w+22+(100*w+22)) = 205*w+46 by omega]
      using a.followedBy (b.followedBy c)
  · change Function.update q SitePost.flagPort _ = _
    simp only [q, Function.update_self, Function.update_idem]
    exact replaceFlags ..

end TeamTapeSorting

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingOffsets

/-!
# Constant-cost queries of the public routing schedule

A relay number is obtained by skipping the two ordered endpoints. Its rank is
obtained by undoing those skips. These formulas use comparisons and unit
increments in place of a search through the relay pool. Prefix sums can be
tabulated in public work; accessing an individual routed bit then needs one
table lookup, one quotient and one addition.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Finset

variable {R : ℕ}

/-- Insert one missing team number in an increasing enumeration. -/
def skip (missing i : ℕ) : ℕ := if i < missing then i else i + 1

/-- Inverse ordinal on all teams other than the missing one. -/
def unskip (missing i : ℕ) : ℕ := if i ≤ missing then i else i - 1

private theorem unskip_skip (m i : ℕ) : unskip m (skip m i) = i := by
  unfold skip unskip
  split_ifs <;> omega

private theorem skip_strictMono (m : ℕ) : StrictMono (skip m) := by
  intro a b hab
  unfold skip
  split_ifs <;> omega

/-- Evaluate a relay ordinal without constructing the pool as a list. -/
def skipEnds (u w : Fin R) (i : Fin (R - 2)) : Fin R :=
  ⟨skip (max u w).val (skip (min u w).val i.val), by
    have hi := i.isLt
    unfold skip
    split_ifs <;> omega⟩

private theorem skipEnds_eq {u w : Fin R} (h : u ≠ w) :
    skipEnds u w = (pool u w).orderEmbOfFin (pool_card h) := by
  apply orderEmbOfFin_unique
  · intro i
    have avoid {a b : ℕ} (hab : a < b) (j : ℕ) :
        skip b (skip a j) ≠ a ∧ skip b (skip a j) ≠ b := by
      unfold skip
      split_ifs <;> omega
    have tofin (v : Fin R) : skipEnds u w i ≠ v ↔ (skipEnds u w i).val ≠ v.val :=
      not_congr Fin.ext_iff
    simp only [pool, mem_erase, mem_univ, and_true]
    rw [tofin w, tofin u]
    change skip _ (skip _ _) ≠ w.val ∧ skip _ (skip _ _) ≠ u.val
    rcases lt_or_gt_of_ne h with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact (avoid hlt i.val).symm
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]
      exact avoid hgt i.val
  · intro i j hij
    exact skip_strictMono _ (skip_strictMono _ hij)

/-- Only one modulo and two comparisons with the endpoints are needed to
choose the intermediate team of a particular wire bit. -/
theorem relay_formula (hR : 2 < R) {u w : Fin R} (h : u ≠ w) (j : ℕ) :
    (relay hR h j).val = skip (max u w).val (skip (min u w).val (j % (R-2))) := by
  unfold relay
  rw [← skipEnds_eq h]
  rfl

/-- The opposite direction for the public schedule uses two comparisons and
at most two subtractions to find the ordinal of a particular relay. -/
theorem relayRank_formula {u w v : Fin R} (h : u ≠ w) (hv : v ∈ pool u w) :
    (relayRank h hv).val = unskip (min u w).val (unskip (max u w).val v.val) := by
  have hx : (pool u w).orderEmbOfFin (pool_card h) (relayRank h hv) = v := by
    change (((pool u w).orderIsoOfFin (pool_card h)) (((pool u w).orderIsoOfFin (pool_card h)).symm
      ⟨v, hv⟩)).val = v
    rw [OrderIso.apply_symm_apply]
  rw [← skipEnds_eq h] at hx
  have he := congrArg Fin.val hx
  change skip _ (skip _ (relayRank h hv).val) = v.val at he
  rw [← he, unskip_skip, unskip_skip]

/-- The public interval length uses a constant number of word operations,
regardless of the number of wires in this pair. -/
theorem scheduledLength_formula (u w v : Fin R) (width : ℕ) :
    scheduledLength u w v width =
      if u ≠ w ∧ v ≠ u ∧ v ≠ w then
        strideCount (R - 2) (unskip (min u w).val (unskip (max u w).val v.val)) width
      else 0 := by
  by_cases h : u ≠ w
  · by_cases hv : v ∈ pool u w
    · have ends : v ≠ u ∧ v ≠ w := by simpa [pool, and_comm] using hv
      rw [scheduledLength, dite_eq_left h, dite_eq_left hv, relayRank_formula h hv,
        ite_eq_left ⟨h, ends⟩]
    · have ends : ¬ (u ≠ w ∧ v ≠ u ∧ v ≠ w) := fun x ↦ hv (by simpa [pool, and_comm] using x.2)
      rw [scheduledLength, dite_eq_left h, dite_eq_right hv, ite_eq_right ends]
  · simp [scheduledLength, h]

/-- The tabulated base of the demand interval for `w` in one direction of a
physical block. There is one table entry per ordered triple of teams. -/
def baseOffset (width : Fin R → Fin R → ℕ) (u v w : Fin R) : ℕ :=
  ∑ i : Fin w.val, let y := Fin.castLE w.isLt.le i
    scheduledLength u y v (demand width u y)

/-- The table is computed successively in partner order. One new length and
one addition produce each next entry; previous entries are reused. -/
theorem baseOffset_next (width : Fin R → Fin R → ℕ) (u v : Fin R) (j : ℕ) (hj : j+1 < R) :
    let w : Fin R := ⟨j, by omega⟩
    baseOffset width u v ⟨j + 1, hj⟩ =
      baseOffset width u v w + scheduledLength u w v (demand width u w) := by
  dsimp only [baseOffset]
  rw [Fin.sum_univ_castSucc]
  rfl

/-- Once the base table is stored, an individual wire does not scan other
wires or other teams to obtain its position. -/
theorem lookup_address (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R)
    (p : Hop hR width u v) :
    (legEquiv hR width u v p).val = baseOffset width u v p.1 + p.2.val / (R - 2) :=
  legEquiv_address hR width u v p

/-- A public table with all directions and partners has exactly cubic size. -/
theorem baseTable_size (R : ℕ) : Fintype.card (Fin R × Fin R × Fin R) = R ^ 3 := by
  simp [pow_succ, mul_assoc]

end Routing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDirectoryBits

/-! # Bitwise correspondence for compact private and live demands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- Every private bit is delivered once in one of the two possible tail pieces. The
source address is the original address in the concatenated reserved tails and the
destination is the proper offset at its assigned bundle/site. -/
theorem Layout.private_bit (d : Layout) (placed : ℕ → ℕ × ℕ) (j : ℕ)
    (ht : 0 < d.literal/2) (short : d.description ≤ d.literal/2) (bit : Fin d.description) :
    ∃! k : Fin 2, ∃ delta : ℕ,
      let row := d.privateRow placed j k
      delta < row.width ∧ row.cell = (placed j).1 ∧
        row.slot + delta = (placed j).2 + bit ∧
        (row.team * d.processors + row.processor)*(d.literal/2) +
          (row.offset + delta - (d.literal-d.literal/2)) = j*d.description + bit := by
  let start := j*d.description
  let tail := d.literal/2
  let sl (k : Fin 2) := slice start d.description tail k
  obtain ⟨k,hk,huniq⟩ := short_slice_cover (start := start) ht short bit
  have lower (x : Fin 2) : start ≤ (sl x).1 ∧ (start/tail+x)*tail ≤ (sl x).1 := by
    simp [sl,slice]
  refine ⟨k,⟨start+bit-(sl k).1,?_,rfl,?_,?_⟩,?_⟩
  · change start+bit-(sl k).1 < (sl k).2
    change (sl k).1 ≤ start+bit ∧ start+bit < (sl k).1 + (sl k).2 at hk
    omega
  · change (placed j).2 + ((sl k).1-start) + (start+bit-(sl k).1) = _
    have := (lower k).1
    change (sl k).1 ≤ start+bit ∧ _ at hk
    omega
  · let a := start/tail+k.val
    change (a/d.processors*d.processors+a%d.processors)*tail +
      (d.literal-tail+((sl k).1-a*tail)+(start+bit-(sl k).1)-(d.literal-tail)) = start+bit
    rw [Nat.div_add_mod' a d.processors]
    have hlow : a*tail ≤ (sl k).1 := (lower k).2
    change (sl k).1 ≤ start+bit ∧ _ at hk
    omega
  · rintro k' ⟨delta, hd, _, he, _⟩
    apply huniq
    change delta < (sl k').2 at hd
    change (placed j).2 + ((sl k').1-start) + delta = (placed j).2 + bit at he
    change (sl k').1 ≤ start+bit ∧ start+bit < (sl k').1 + (sl k').2
    have := (lower k').1
    omega

/-- Every bit of a literal or extra field is delivered in precisely one site-block
piece. Both offsets are measured in their actual ranges, and the block's placement
selects the receiving cell. -/
theorem Layout.live_bit (d : Layout) (placed : ℕ → ℕ × ℕ) (t p f : ℕ)
    (hb : 0 < d.block) (bit : Fin d.literal) :
    let start := p*d.stride + f*(d.literal+(d.teams-1)*d.link)
    let pos := start + bit
    let dest := placed (t*d.sites+pos/d.block)
    ∃! k : Fin (d.literal/d.block+2), ∃ delta : ℕ,
      let row := d.liveRow placed t p f k
      delta < row.width ∧ row.offset + delta = bit ∧ row.cell = dest.1 ∧
        row.slot + delta = dest.2 + pos%d.block := by
  dsimp only
  let start := p*d.stride + f*(d.literal+(d.teams-1)*d.link)
  let sl (k : ℕ) := slice start d.literal d.block k
  let pos := start + bit
  obtain ⟨k,hk,hu⟩ := slice_cover (start := start) hb bit
  have h : (sl k).1 ≤ pos ∧ pos < (sl k).1+(sl k).2 := hk
  have hi := (mem_slice_iff ..).mp hk
  have hp : pos / d.block = start/d.block+k.val := by
    apply Nat.le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr (by simpa [Nat.succ_mul] using hi.2.2.2))
    · exact (Nat.le_div_iff_mul_le hb).mpr hi.2.2.1
  have hlo : start ≤ (sl k).1 ∧ (start/d.block+k.val)*d.block ≤ (sl k).1 := by simp [sl,slice]
  refine ⟨k, ⟨pos-(sl k).1,?_,?_,?_,?_⟩,?_⟩
  · change pos-(sl k).1 < (sl k).2
    omega
  · change (sl k).1-start + (pos-(sl k).1) = bit.val
    dsimp [pos] at *
    omega
  · change (placed (t*d.sites + (start/d.block+k.val))).1 = (placed (t*d.sites+pos/d.block)).1
    rw [hp]
  · change (placed (t*d.sites+(start/d.block+k.val))).2 + ((sl k).1-(start/d.block+k.val)*d.block) +
      (pos-(sl k).1) = (placed (t*d.sites+pos/d.block)).2 + pos%d.block
    have hm := Nat.div_add_mod' pos d.block
    rw [hp] at hm ⊢
    omega
  · rintro k' ⟨delta,hd,he,_,_⟩
    apply hu
    change delta < (sl k').2 at hd
    change (sl k').1-start + delta = bit.val at he
    have hlow : start ≤ (sl k').1 := by simp [sl,slice]
    change (sl k').1 ≤ start+bit ∧ start+bit < (sl k').1+(sl k').2
    omega

/-- With the consecutive initial-site slot allocation, all three passes together inspect
at most eight candidates per team and initial site, independently of the bit widths. -/
theorem Layout.candidates_le (d : Layout) (hb : 0 < d.block) (fields : d.fields ≤ 2)
    (room : d.processors*d.literal ≤ d.sites*d.block) (sites : d.processors ≤ d.sites)
    (entries : d.entries ≤ d.teams*d.sites) : d.candidates ≤ 8*(d.teams*d.sites) := by
  have hmul : (d.processors*(d.literal/d.block))*d.block ≤ d.sites*d.block := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)).trans room
  have hpieces : d.processors*(d.literal/d.block+2) ≤ 3*d.sites := by
    have h := Nat.le_of_mul_le_mul_right hmul hb
    rw [Nat.mul_add]
    omega
  calc
    d.candidates = 2*d.entries + (d.teams*d.fields)*(d.processors*(d.literal/d.block+2)) := by
      unfold candidates; ring
    _ ≤ 2*(d.teams*d.sites) + (d.teams*2)*(3*d.sites) := Nat.add_le_add
      (Nat.mul_le_mul_left _ entries) (Nat.mul_le_mul (Nat.mul_le_mul_left _ fields) hpieces)
    _ = _ := by ring

/-- Reading a private source through the concatenated processor tails returns the
original bit in the bundle/site description, with the same row-major offset as the router. -/
theorem Layout.private_storage (d : Layout) (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    (strings : Fin d.entries → Fin d.description → Bool) (j : Fin d.entries) (b : Fin d.description) :
    let width : Fin d.entries → ℕ := fun _ => d.description
    let cap : ∑ x, width x ≤ d.teams*d.processors*(d.literal/2) := by simpa [width] using fits
    let a := tailAddress width cap ⟨j,b⟩
    (finProdFinEquiv a).val = j.val*d.description+b.val ∧ storeTails width strings a = strings j b := by
  dsimp only
  refine ⟨?_,read_stored_bit ..⟩
  rw [tailAddress_linear]
  simp

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPins

/-!
# Binary pin fields and padded residue indices

A pin stores one finite-field basis coordinate followed by the Laurent
exponents, all in fixed-width binary fields. Adding the box radius encodes
signed exponents. Extra binary words are rejected by coordinate range tests,
so a program never indexes an array by the entire matrix index.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open ResiduePins ResidueBox VPVNP.RAMSerialization VPVNP.BurstRAM
open scoped Classical

/-- One binary field encoding each allowed index exactly once. -/
structure PinCodec (I : Type*) (d : ℕ) where
  /-- Canonical pin bits for the index. -/
  encode : I → Fin d → Bool
  /-- Range-check all fields and recover the index, or reject the word. -/
  decode : (Fin d → Bool) → Option I
  /-- Successful words have exactly one canonical representation. -/
  decode_eq_some : ∀ b i, decode b = some i ↔ b = encode i

variable {h β H w : ℕ}

/-- The basis address, shifted time exponent and shifted parameter exponents, in field order. -/
def pinWords (hβ : β ≤ 2^w) (hH : 2*H < 2^w) (i : Index (Fin β) (Fin h) H) :
    Fin (h+2) → Word w :=
  let x (k : Option (Fin h)) : Word w :=
    ⟨(i.2.val k + H).toNat, by
      have bound : i.2.val k ≤ H := by cases k with
        | none => exact i.2.property.1.2
        | some j => exact (i.2.property.2 j).2
      omega⟩
  Fin.cons (i.1.castLE hβ) (Fin.cons (x none) fun j => x (some j))

/-- Admissible binary fields for a pin, with nonnegative parameter exponents. -/
def within (β H : ℕ) (a : Fin (h+2) → Word w) : Prop :=
  (a 0).val < β ∧ (a 1).val ≤ 2*H ∧
    ∀ j : Fin h, H ≤ (a j.succ.succ).val ∧ (a j.succ.succ).val ≤ 2*H

private def wordsIndex (a : Fin (h+2) → Word w) (ha : within β H a) : Index (Fin β) (Fin h) H :=
  (⟨(a 0).val, ha.1⟩, ⟨fun k => match k with
    | none => ((a 1).val : ℤ) - H
    | some j => ((a j.succ.succ).val : ℤ) - H, by
      refine ⟨⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩⟩
      · change - (H : ℤ) ≤ ((a 1).val : ℤ) - H
        omega
      · change ((a 1).val : ℤ) - H ≤ H
        have := ha.2.1; omega
      · change 0 ≤ ((a j.succ.succ).val : ℤ) - H
        have := (ha.2.2 j).1; omega
      · change ((a j.succ.succ).val : ℤ) - H ≤ H
        have := (ha.2.2 j).2; omega⟩)

private theorem pinWords_valid (hβ : β ≤ 2^w) (hH : 2*H < 2^w) (i : Index (Fin β) (Fin h) H) :
    within β H (pinWords hβ hH i) := by
  refine ⟨by simp [pinWords], ?_, fun j => ?_⟩
  · change (i.2.val none + H).toNat ≤ 2*H
    have := i.2.property.1.2; omega
  · change H ≤ (i.2.val (some j) + H).toNat ∧ (i.2.val (some j) + H).toNat ≤ 2*H
    have := i.2.property.2 j; omega

private theorem wordsIndex_pinWords (hβ : β ≤ 2^w) (hH : 2*H < 2^w)
    (i : Index (Fin β) (Fin h) H) : wordsIndex (pinWords hβ hH i) (pinWords_valid ..) = i := by
  apply Prod.ext
  · apply Fin.ext; rfl
  · apply Subtype.ext; funext k
    cases k with
    | none =>
      change (((i.2.val none + H).toNat : ℕ) : ℤ) - H = i.2.val none
      have := i.2.property.1.1; omega
    | some j =>
      change (((i.2.val (some j) + H).toNat : ℕ) : ℤ) - H = i.2.val (some j)
      have := (i.2.property.2 j).1; omega

private theorem pinWords_wordsIndex (hβ : β ≤ 2^w) (hH : 2*H < 2^w)
    (a : Fin (h+2) → Word w) (ha : within β H a) : pinWords hβ hH (wordsIndex a ha) = a := by
  funext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun i => ?_) j) j
  · apply Fin.ext; rfl
  · apply Fin.ext; change (((a 1).val : ℤ) - H + H).toNat = (a 1).val; simp
  · apply Fin.ext
    change (((a i.succ.succ).val : ℤ) - H + H).toNat = (a i.succ.succ).val
    simp

/-- Explicit coding used by the live and substituted pins of a numbered
residue chart. Only individual `w`-bit words are decoded. -/
noncomputable def boxPinCodec (h : ℕ) (hβ : β ≤ 2^w) (hH : 2*H < 2^w) :
    PinCodec (Index (Fin β) (Fin h) H) ((h+2)*w) where
  encode i := arrayBits _ _ (pinWords hβ hH i)
  decode b :=
    let a := (arrayBits _ _).symm b
    if ha : within β H a then some (wordsIndex a ha) else none
  decode_eq_some b i := by
    let a := (arrayBits _ _).symm b
    change (if ha : within β H a then some (wordsIndex a ha) else none) = some i ↔ _
    constructor
    · split_ifs with ha
      · intro he
        obtain rfl := Option.some.inj he
        rw [pinWords_wordsIndex]
        exact ((arrayBits _ _).apply_symm_apply _).symm
      · simp
    · rintro rfl
      have he : a = pinWords hβ hH i := (arrayBits _ _).symm_apply_apply _
      have ha : within β H a := he ▸ pinWords_valid hβ hH i
      rw [dite_eq_left ha]
      congr 1
      simpa only [he] using wordsIndex_pinWords hβ hH i

/-- The box codec accepts exactly when its decoded words pass the component range checks. -/
theorem boxPinCodec_decode_isSome_iff (hβ : β ≤ 2^w) (hH : 2*H < 2^w)
    (b : Fin ((h+2)*w) → Bool) :
    ((boxPinCodec h hβ hH).decode b).isSome = true ↔ within β H ((arrayBits (h+2) w).symm b) := by
  simp only [boxPinCodec]
  split_ifs <;> simp_all

/-- A chosen bit of a chosen pin field is an actual little-endian array bit. -/
theorem boxPinCodec_encode_word_get (hβ : β ≤ 2^w) (hH : 2*H < 2^w)
    (i : Index (Fin β) (Fin h) H) (f : Fin (h+2)) (j : Fin w) :
    (boxPinCodec h hβ hH).encode i (finProdFinEquiv (f,j)) =
      VPVNP.RAMSerialization.wordBits w (pinWords hβ hH i f) j := arrayBits_at ..

/-- Extending a contribution by zero on all rejected binary indices preserves
its finite sum. This includes all extra rows of the padded matrix. -/
theorem PinCodec.sum_decode {I A : Type*} [Fintype I] [AddCommMonoid A] {d : ℕ}
    (codec : PinCodec I d) (f : I → A) :
    ∑ b, (codec.decode b).elim 0 f = ∑ i, f i := by
  have henc (i) := (codec.decode_eq_some (codec.encode i) i).mpr rfl
  let inc : I ↪ (Fin d → Bool) := ⟨codec.encode, fun i j he =>
    Option.some.inj ((henc i).symm.trans (he ▸ henc j))⟩
  calc
    _ = ∑ b ∈ Finset.univ.map inc, (codec.decode b).elim 0 f := by
      apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro b _ hb
      cases h : codec.decode b with
      | none => rfl
      | some i =>
        exact (hb (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, ((codec.decode_eq_some _ _).mp h).symm⟩)).elim
    _ = _ := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (codec.decode (codec.encode i)).elim 0 f = _
      rw [henc]
      rfl

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueFourierCount

/-!
# Binary counting of an interpolation entry

Section 10.2 sums over canonical encodings of field elements. Invalid encodings and
zero field elements are rejected. After a prime-field linear coordinate projection,
the final binary guess realizes a prime-field weight by that many accepting paths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open ResidueBox
open scoped BigOperators Classical

variable {ι σ E K : Type*} [Fintype ι] [Fintype σ] [Field E] [Field K] [Fintype K]

/-- The local field expression contributed by a valid tuple to the coefficient reader. -/
noncomputable def pathSummand (φ : E →+* K) (q : ℕ) (g : ι → MvPolynomial (Option σ) E)
    (a b : E) (e μ k : Exponent σ) (x : Option σ → Kˣ) : K :=
  let j := sourceIndex q (k - μ)
  if inShiftedBox e j ((q - 1) * ∑ t, (g t).totalDegree) then
    (φ a * ((Fintype.card Kˣ : K) ^ Fintype.card (Option σ))⁻¹) *
      ((φ b * monomialValue x e * ∏ t, MvPolynomial.eval₂ φ (fun i => (x i : K)) (g t) ^
        (q - 1)) * monomialValue x (-j))
  else 0

/-- The sum of the local field expressions is the embedded row coefficient. -/
theorem entry_eq_pathSum (φ : E →+* K) (q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (a b : E) (e μ k : Exponent σ)
    (hwidth : (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ) :
    φ ((rowPolynomial q hq g (RingHom.id E) a b e μ).coeff k) =
      ∑ x : Option σ → Kˣ, pathSummand φ q g a b e μ k x := by
  rw [entry_on_grid φ q hq g a b e μ k hwidth]
  by_cases h : inShiftedBox e (sourceIndex q (k - μ)) ((q - 1) * ∑ t, (g t).totalDegree)
  · simp only [pathSummand, h, ite_true, ← Finset.mul_sum, mul_assoc]
  · simp [pathSummand, h]

/-- A binary field word has just enough bits to represent all field elements. -/
abbrev FieldWord (K : Type*) [Fintype K] := Fin (2 ^ Nat.clog 2 (Fintype.card K))

/-- Decode a canonical field word. Out-of-range words decode to zero, which the
multiplicative-grid test rejects. -/
def decodeWord (enc : K ≃ Fin (Fintype.card K)) (w : FieldWord K) : K :=
  if h : w.val < Fintype.card K then enc.symm ⟨w.val, h⟩ else 0

private def encodeUnit (enc : K ≃ Fin (Fintype.card K)) (x : Kˣ) : FieldWord K :=
  (enc x.val).castLE (Nat.le_pow_clog (by decide) _)

private theorem decode_encode (enc : K ≃ Fin (Fintype.card K)) (x : Kˣ) :
    decodeWord enc (encodeUnit enc x) = x.val := by
  simp [decodeWord, encodeUnit]

private theorem encode_decode (enc : K ≃ Fin (Fintype.card K)) (w : FieldWord K)
    (h : decodeWord enc w ≠ 0) : encodeUnit enc (Units.mk0 _ h) = w := by
  have hlt : w.val < Fintype.card K := by
    by_contra hlt
    exact h (by simp [decodeWord, hlt])
  apply Fin.ext
  simp [encodeUnit, decodeWord, hlt]

private def encodeGrid (enc : K ≃ Fin (Fintype.card K)) : (ι → Kˣ) ↪ (ι → FieldWord K) where
  toFun x i := encodeUnit enc (x i)
  inj' := by
    intro x y he
    funext i
    apply Units.ext
    simpa only [decode_encode] using congrArg (decodeWord enc) (congrFun he i)

/-- Extend the grid summand by zero to all tuples of binary words. -/
def wordValue {R : Type*} [Zero R] (enc : K ≃ Fin (Fintype.card K))
    (f : (ι → Kˣ) → R) (w : ι → FieldWord K) : R :=
  let _ : DecidableEq K := enc.decidableEq
  let _ : Decidable (∀ i, decodeWord enc (w i) ≠ 0) := Fintype.decidableForallFintype
  if h : ∀ i, decodeWord enc (w i) ≠ 0 then f (fun i => Units.mk0 _ (h i)) else 0

/-- Rejection of invalid or zero entries leaves each multiplicative-grid tuple exactly once. -/
theorem sum_wordValue {R : Type*} [AddCommMonoid R] (enc : K ≃ Fin (Fintype.card K))
    (f : (ι → Kˣ) → R) :
    ∑ w : ι → FieldWord K, wordValue enc f w = ∑ x : ι → Kˣ, f x := by
  classical
  let c := encodeGrid (ι := ι) enc
  have henc (x : ι → Kˣ) : wordValue enc f (c x) = f x := by
    have h (i : ι) : decodeWord enc (c x i) ≠ 0 := by
      change decodeWord enc (encodeUnit enc (x i)) ≠ 0
      rw [decode_encode]
      exact (x i).ne_zero
    rw [wordValue, dite_eq_left h]
    congr 1
    funext i
    apply Units.ext
    exact decode_encode enc (x i)
  calc
    _ = ∑ w ∈ Finset.univ.map c, wordValue enc f w := by
      apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro w _ hw
      have hn : ¬∀ i, decodeWord enc (w i) ≠ 0 := by
        intro h
        apply hw
        refine Finset.mem_map.mpr ⟨fun i => Units.mk0 _ (h i), Finset.mem_univ _, ?_⟩
        funext i
        exact encode_decode enc (w i) (h i)
      simp [wordValue, hn]
    _ = _ := by simp only [Finset.sum_map, henc]

/-- The final word guess realizes an arbitrary prime-field element by Boolean outputs. -/
theorem count_prime_weight (p : ℕ) [Fact p.Prime] (v : ZMod p) :
    (∑ y : Fin (2 ^ Nat.clog 2 p), if y.val < v.val then (1 : ZMod p) else 0) = v := by
  rw [Finset.sum_boole, ← Fintype.card_subtype (fun y : Fin (2 ^ Nat.clog 2 p) => y.val < v.val),
    Fintype.card_fin_lt_of_le ((ZMod.val_lt v).le.trans (Nat.le_pow_clog (by decide) _)),
    ZMod.natCast_zmod_val]

omit [Fintype K] in
/-- Each base-field coordinate extends to a prime-field linear map on the grid field. -/
theorem exists_coordinate_extension (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) E] [Algebra (ZMod p) K] (φ : E →ₐ[ZMod p] K)
    (π : E →ₗ[ZMod p] ZMod p) :
    ∃ π' : K →ₗ[ZMod p] ZMod p, π'.comp φ.toLinearMap = π := by
  obtain ⟨r, hr⟩ := φ.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr φ.injective)
  refine ⟨π.comp r, ?_⟩
  rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]

/-- The specified prime-field coordinate of (10.3) is the sum of the actual zero/one
outputs, using one binary word per field coordinate and one for the final threshold test. -/
theorem entry_binary_count (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]
    (φ : E →ₐ[ZMod p] K) (π : E →ₗ[ZMod p] ZMod p) (enc : K ≃ Fin (Fintype.card K)) :
    ∃ π' : K →ₗ[ZMod p] ZMod p, π'.comp φ.toLinearMap = π ∧
      ∀ (q : ℕ) (hq : 0 < q) (g : ι → MvPolynomial (Option σ) E)
        (a b : E) (e μ k : Exponent σ),
        (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ →
        π ((rowPolynomial q hq g (RingHom.id E) a b e μ).coeff k) =
          ∑ w : Option σ → FieldWord K, ∑ y : Fin (2 ^ Nat.clog 2 p),
            if y.val < (wordValue enc (fun x => π' (pathSummand φ q g a b e μ k x)) w).val
            then 1 else 0 := by
  obtain ⟨π', hπ⟩ := exists_coordinate_extension p φ π
  refine ⟨π', hπ, ?_⟩
  intro q hq g a b e μ k hwidth
  simp_rw [count_prime_weight]
  rw [← hπ, LinearMap.comp_apply]
  change π' (φ.toRingHom _) = _
  rw [entry_eq_pathSum φ.toRingHom q hq g a b e μ k hwidth, map_sum]
  convert! (sum_wordValue enc (fun x => π' (pathSummand φ q g a b e μ k x))).symm using 1 <;>
    apply Finset.sum_congr (Finset.ext fun _ => by simp) <;> intros <;> rfl

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchRawWord

/-! # Converting raw parse-record fields to arithmetic words

The physical encoding puts the least significant bit first. The comparison and
arithmetic expressions read the most significant bit first, with zero extension
when a larger working width is needed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VerifierNetwork ParseBatchSort

/-- Reading the low `w` bits from most to least significant reconstructs the residue. -/
theorem bigValue_testBit (w a : ℕ) :
    value (fun i : Fin w => a.testBit (w-1-i.val)) = a % 2^w := by
  induction w with
  | zero => simp [value, Nat.mod_one]
  | succ w ih =>
    have ht (i : Fin w) : w-i.succ.val = w-1-i.val := by
      simp only [Fin.val_succ]
      omega
    have hb : (a.testBit w).toNat = a / 2^w % 2 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases h : a / 2^w % 2 = 1 <;> simp [h]
      omega
    simp only [value, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, ht, ih, hb,
      pow_succ, Nat.mod_mul (a := 2^w) (b := 2)]
    ring

/-- A constant width-`w` word in most-significant-bit-first order. -/
def constWord {ι : Type*} (w a : ℕ) : Fin w → Expr ι :=
  fun i => .const (a.testBit (w-1-i.val))

/-- A constant word has its prescribed value when the width is sufficient. -/
theorem constWord_value {ι : Type*} (z : ι → Bool) (w a : ℕ) (ha : a < 2^w) :
    wordValue z (constWord w a) = a :=
  (bigValue_testBit w a).trans (Nat.mod_eq_of_lt ha)

/-- Each constant output bit uses a single constant formula node. -/
theorem constWord_size {ι : Type*} (w a : ℕ) (i : Fin w) :
    ((constWord w a i : Expr ι)).size = 1 := rfl

/-- Reverse the bit order of one raw word and zero-pad it to the working width. -/
def rawWord {v : ℕ} (w : ℕ) (f : Fin 6) (i : Fin w) : Expr (BitSlot v) :=
  if h : w-1-i.val < v then .input (.inr (f, ⟨w-1-i.val,h⟩)) else .const false

/-- Extending a raw physical word preserves its unsigned value exactly. -/
theorem rawWord_value {v w : ℕ} (hw : v ≤ w) (f : Fin 6) (z : BitSlot v → Bool) :
    wordValue z (rawWord w f) = (fieldsOfBits z).word f := by
  let a := (RAMSerialization.wordBits v).symm (fun j => z (.inr (f,j)))
  have he (i : Fin w) : (rawWord w f i).eval z = a.val.testBit (w-1-i.val) := by
    by_cases hi : w-1-i.val < v
    · simp only [rawWord, hi, dite_eq_left, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]
      exact (congrFun ((RAMSerialization.wordBits v).apply_symm_apply (fun j => z (.inr (f,j))))
        ⟨w-1-i.val, hi⟩).symm.trans (LiveHeader.testBit_wordBits a _).symm
    · have hlt := a.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi))
      simp [rawWord, hi, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
        Nat.testBit_eq_false_of_lt hlt]
  simp only [wordValue, he, bigValue_testBit, word_fieldsOfBits]
  exact Nat.mod_eq_of_lt (a.isLt.trans_le (Nat.pow_le_pow_right (by decide) hw))

/-- Every bit of an extended field costs exactly one node. -/
theorem rawWord_size {v w : ℕ} (f : Fin 6) (i : Fin w) :
    ((rawWord w f i : Expr (BitSlot v))).size = 1 := by
  unfold rawWord
  split <;> rfl

end ParseRecords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenNetworkHistory

/-!
# Adaptive profile choices

An epoch may choose different charged cables, placements and profiles after
each previous choice. A path records public profiles, while the sums over
private wires stay inside the concrete networks at the leaves.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

/-- A placed pack with its local coefficient tables and specified free ports. -/
structure Pack (D : ℕ) (P : Type*) (bits : P → ℕ) (R : Type*) where
  /-- The sites, cables and attachments in this pack. -/
  layout : Network D P bits
  /-- Local factors read their incident indices. -/
  table : layout.Tables R

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {R : Type*} [CommSemiring R]

/-- Tensor on the surviving external connections. -/
noncomputable def Pack.tensor (p : Pack D P bits R) := p.layout.value p.table

/-- Local data supplied by a grouped shortening at a particular pack. -/
structure Replacement (p : Pack D P bits R) where
  /-- Cables selected by public geometry and previous choices. -/
  cables : Finset p.layout.Edge
  /-- Number of joint profiles of the matched bundles. -/
  count : ℕ
  /-- Wiring of each profile between the retained endpoint slots. -/
  profile : Fin count → Network D (p.layout.CutPorts cables) (p.layout.cutWidths cables)
  /-- Local tables in the profile wiring, including selector constraints. -/
  entry : ∀ i, (profile i).Tables R
  /-- The grouped identity on all exposed strings before attaching exterior factors. -/
  joint : ∀ s, p.layout.cutEquality cables s = ∑ i, (profile i).value (entry i) s

/-- The pack obtained by actual cable removal and insertion of a profile network. -/
noncomputable def Replacement.branch {p : Pack D P bits R} (r : Replacement p)
    (i : Fin r.count) : Pack D P bits R where
  layout := (p.layout.cut r.cables).sew (r.profile i)
  table := (p.layout.cut r.cables).sewTables (r.profile i)
    (p.layout.cutTables r.cables p.table) (r.entry i)

/-- A replacement preserves the tensor as an ordinary finite sum. -/
theorem Replacement.sum_branches {p : Pack D P bits R} (r : Replacement p) (x : Ports bits) :
    p.tensor x = ∑ i, (r.branch i).tensor x :=
  p.layout.value_replace r.cables p.table r.profile r.entry r.joint x

/-- A finite tree of adaptive replacements, indexed by the current pack.
Each successor's wiring can depend on the complete profile path leading to it. -/
inductive History : Pack D P bits R → Type _ where
  /-- Stop with the current concrete network. -/
  | stop (p : Pack D P bits R) : History p
  /-- Apply an exact change of representation, such as splitting a cable into
  ordered intervals, without adding a choice to the public path. -/
  | refinePack {p q : Pack D P bits R} (eq : ∀ x, p.tensor x = q.tensor x)
      (next : History q) : History p
  /-- Perform a replacement and continue independently along every profile branch. -/
  | step {p : Pack D P bits R} (r : Replacement p)
      (next : ∀ i : Fin r.count, History (r.branch i)) : History p

/-- One output network per full profile path, retaining multiplicities. -/
noncomputable def History.outputs {p : Pack D P bits R} : History p → List (Pack D P bits R)
  | .stop q => [q]
  | .refinePack _ next => next.outputs
  | .step r next => (List.ofFn (fun i : Fin r.count => (next i).outputs)).flatten

/-- The tensor of a finite pack equals the ordinary sum of the tensors of
its output packs, even when the replacement at a successor cuts selector
cables introduced along its own profile path. -/
theorem History.sum_outputs {p : Pack D P bits R} (history : History p) (x : Ports bits) :
    p.tensor x = (history.outputs.map (fun q => q.tensor x)).sum := by
  induction history with
  | stop q => simp [outputs]
  | refinePack eq _ ih => exact (eq x).trans ih
  | step r next ih =>
    rw [r.sum_branches x]
    simp only [outputs, List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => ih i

end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingProfileSize

/-!
# Description and expanded size of a profile

A histogram of a `j`-letter word over an `A`-letter alphabet can be sent as
`A * ⌈log₂(j+1)⌉` bits. For a fixed identity, the profile wiring reads
linearly many bit positions and evaluates linearly many of the original local
tables. The constants below count all selector, feeder and internal cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A j D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

/-- Profiles attainable by the given word length and alphabet. -/
def profiles (A j : ℕ) : Finset (Fin A → ℕ) := Finset.univ.image (@histogram A j)

/-- An attainable histogram has every count in `[0, j]`. -/
def countDigits (p : profiles A j) : Fin A → Fin (j + 1) := fun a => ⟨p.val a, by
  obtain ⟨w, _, hw⟩ := Finset.mem_image.mp p.property
  rw [← hw]
  have h : (positions w a).card ≤ j := by simpa using (positions w a).card_le_univ
  exact Nat.lt_succ_of_le h⟩

/-- No two profiles have the same fixed tuple of counts. -/
theorem countDigits_injective : Function.Injective (@countDigits A j) := by
  intro p q h
  exact Subtype.ext (funext fun a => congrArg Fin.val (congrFun h a))

/-- At most polynomially many profiles in `j`, with the identity fixed. -/
theorem profile_count (A j : ℕ) : (profiles A j).card ≤ (j + 1) ^ A := by
  simpa using Fintype.card_le_of_injective (@countDigits A j) countDigits_injective

/-- A single description of the public histogram using `A * clog 2 (j+1)` bits. -/
def profileDescription (p : profiles A j) : Fin (A * Nat.clog 2 (j + 1)) → Bool :=
  spokeBlocks.symm (fun a => encode (countDigits p a))

/-- The histogram description is lossless. -/
theorem profileDescription_injective : Function.Injective (@profileDescription A j) := by
  intro p q h
  apply countDigits_injective
  have he := spokeBlocks.symm.injective h
  funext a
  apply Fin.ext
  simpa only [encode, Equiv.apply_symm_apply, Fin.val_castLE] using
    congrArg (fun s => (finFunctionFinEquiv s).val) (congrFun he a)

variable (N : Fin A → Network D P bits)
variable (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)

/-- Sum of the bit widths of all the selector spokes, zero-length feeders,
and internal term-bank cables. -/
theorem totalWidth (j : ℕ) (p : Fin A → ℕ) (hp : ∑ a, p a = j) :
    (∑ e, (network N place hball j p).width e) =
      j * (Fintype.card P * Nat.clog 2 A + ∑ u, bits u) +
        ∑ a, p a * (∑ e, (N a).width e) := by
  dsimp (config := { instances := true }) only [network]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type]
  dsimp only
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [← Finset.sum_mul, hp]
  simp only [Nat.cast_id]
  ring

/-- Count the external bit positions, both endpoint reads of every cable
position, and every one-copy local table used at the banks. This total is
bounded linearly in `j` by a constant fixed by the finite identity. -/
theorem expanded_reads_le (j : ℕ) (p : Fin A → ℕ) (hp : ∑ a, p a = j) :
    (∑ u, j * bits u) + 2 * (∑ e, (network N place hball j p).width e) +
      (∑ a, p a * Fintype.card (N a).Site) ≤
      j * ((∑ u, bits u) + 2 * (Fintype.card P * Nat.clog 2 A + (∑ u, bits u) +
        ∑ a, ∑ e, (N a).width e) + ∑ a, Fintype.card (N a).Site) := by
  have hbound (f : Fin A → ℕ) : ∑ a, p a * f a ≤ j * ∑ a, f a := by
    rw [← hp, Finset.sum_mul]
    gcongr with a
    exact Finset.single_le_sum (fun b _ => Nat.zero_le (f b)) (Finset.mem_univ a)
  rw [← Finset.mul_sum, totalWidth N place hball j p hp]
  calc
    _ ≤ j * (∑ u, bits u) + 2 * (j * (Fintype.card P * Nat.clog 2 A + ∑ u, bits u) +
        j * ∑ a, ∑ e, (N a).width e) + j * ∑ a, Fintype.card (N a).Site := by
      gcongr <;> apply hbound
    _ = _ := by ring

end Crossing.Profile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingIdentity

/-!
# The antipodal identity supplied by border interpolation

All power slots are gathered at their original terminals into a single cable
of width `t*m`. The resulting exact finite identity already pays for a selector
sent to every terminal, as required before using the histogram wiring.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open scoped BigOperators
variable {D m t : ℕ} {K : Type*} [Field K]

/-- Equality of the antipodal words in every coordinate direction. -/
def antipodalTensor (K : Type*) [Field K] (D m : ℕ)
    (x : Ports (fun _ : Fin D × Bool => m)) : K :=
  if ∀ i : Fin D, x (i, false) = x (i, true) then 1 else 0

/-- The bundled antipodal tensor is the product of the equality tests on all its slots. -/
theorem antipodalTensor_bundle (x : Ports (fun _ : Fin D × Bool => t * m)) :
    antipodalTensor K D (t*m) x =
      ∏ j : Fin t, antipodalTensor K D m (fun p => Network.portSlices x (j,p)) := by
  classical
  have hslice : (∀ i : Fin D, x (i, false) = x (i, true)) ↔
      ∀ (j : Fin t) (i : Fin D),
        Network.portSlices x (j, (i,false)) = Network.portSlices x (j, (i,true)) := by
    constructor
    · intro h j i
      funext k
      exact congrFun (h i) _
    · intro h i
      funext k
      obtain ⟨⟨j,l⟩, rfl⟩ := finProdFinEquiv.surjective k
      exact congrFun (h j i) l
  unfold antipodalTensor
  by_cases h : ∀ i : Fin D, x (i,false) = x (i,true)
  · simp [h, hslice.mp h]
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := not_forall.mp (mt hslice.mpr h)
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)).symm

/-- A one-copy antipodal identity with the rounded selector cost charged separately.
The cap is common to all terms, so every histogram has the same strict budget. -/
structure PaidIdentity (K : Type*) [Field K] (D m : ℕ) where
  /-- Exact summands, each encoded by a selector word of fixed width. -/
  count : ℕ
  /-- Actual finite cable layouts of the summands. -/
  net : Fin count → Network D (Fin D × Bool) (fun _ => m)
  /-- All field entries needed to realize the exact identity. -/
  table : ∀ a, (net a).Tables K
  placed : ∀ a, (net a).PlacedAt antipodalPosition
  identity : ∀ x, antipodalTensor K D m x = ∑ a, (net a).value (table a) x
  /-- Uniform wire-length cap for an individual exact term. -/
  cap : ℝ
  cost_le : ∀ a, (net a).cost ≤ cap
  strict : cap + 2 * D * (Nat.clog 2 count : ℝ) < 2 * D * m

/-- Lemma 3.3, including the exact rebundled identity and the full control cost:
a finite list of fixed network topologies approximating the antipodal tensor below
the strict budget yields a paid identity at some positive multiple of the width. -/
theorem paidIdentity_of_border {α : Type*} {L : ℕ} (hD : 0 < D) (hL : 0 < L)
    (N : Fin L → Network D (Fin D × Bool) (fun _ => m))
    (T : ∀ _ : α, ∀ i, (N i).Tables K) {w : ℝ}
    (hf : antipodalTensor K D m ∈ imageClosure (Set.range fun z => ∑ i, (N i).value (T z i)))
    (hp : ∀ i, (N i).PlacedAt antipodalPosition) (hw : ∀ i, (N i).cost ≤ w)
    (hsave : w + 2 * D * Real.logb 2 L < 2 * D * m) :
    ∃ t : ℕ, 0 < t ∧ Nonempty (PaidIdentity K D (t*m)) := by
  classical
  let : NeZero D := ⟨Nat.ne_of_gt hD⟩
  obtain ⟨t, ht, e, hcost, hstrict⟩ := network_power_strict_saving hL N T hf hp hw hsave
  let base : Fin t := ⟨0, ht⟩
  refine ⟨t, ht, ⟨{
    count := e.count
    net := fun a => Network.rebundle (bits := fun _ : Fin D × Bool => m) (e.net a) base
    table := fun a => Network.rebundleTables (bits := fun _ : Fin D × Bool => m) (e.net a) base (e.table a)
    placed := fun a => Network.rebundle_placedAt (bits := fun _ : Fin D × Bool => m) (place := antipodalPosition) (e.net a) base (e.placed a)
    identity := ?_
    cap := t * w
    cost_le := ?_
    strict := ?_ }⟩⟩
  · intro x
    rw [antipodalTensor_bundle]
    simp_rw [Network.rebundle_value (bits := fun _ : Fin D × Bool => m)]
    exact e.exact_sum (Network.portSlices x)
  · intro a
    rw [Network.rebundle_cost (bits := fun _ : Fin D × Bool => m) (e.net a) base (e.placed a)]
    exact hcost a
  · push_cast
    linarith only [hstrict]

end Crossing

end BorderVNP
end Computability
end OAI

end
