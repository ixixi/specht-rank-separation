module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0100
public import OAI.Computability.BorderVNP.PlaneProof.S0087
public import OAI.Computability.BorderVNP.PlaneProof.S0094
public import OAI.Computability.BorderVNP.PlaneProof.S0073
public import Mathlib.Algebra.BigOperators.Intervals
public import OAI.Computability.VPVNP.RAMTapeWord
public import OAI.Computability.BorderVNP.PlaneProof.S0101

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamTapeInputRouteDispatch

/-! # Dispatching one or two virtual sorter banks from pinned geometry bits

The routing program always prepares its primary bank. It reads the physical presence bit
in the literal and retains it for the subsequent verifier. Only a true bit stages the
second bank, using the following tagged virtual index and the next interior link segment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape TeamTapeSorting RAMSerialization

variable {d e w : ℕ}

/-- The remembered presence bit for the second virtual site. -/
abbrev secondFlag : Port := .work .size

/-- Optional secondary index field, with a physical presence bit at its head. -/
def secondId (v : Option (Word d)) : List Bool :=
  match v with
  | none => [false]
  | some u => true :: Evaluator.InputBank.fieldBits (wordBits u)

/-- The public metadata consumed by all router setup phases. -/
def metadataBits (n e w : ℕ) (v : Word d) (other : Option (Word d)) : List Bool :=
  sizeBits n d e w ++ (Evaluator.InputBank.fieldBits (wordBits v) ++ secondId other)

/-- Real-owner link bits. Absence of a second virtual block consumes no payload. -/
def ownerBits (a : Fields d e w) (v : Word d) (other : Option (Word d)) : List Bool :=
  rowBits a v ++ (other.elim [] (rowBits a))

private def flag (b : Bool) : FiniteRoutine Port := .ofRoutine (Routine.push secondFlag b)

private def optionalSite : FiniteRoutine Port := .ofRoutine (Routine.popCase metadata
  (Routine.halt false) (flag false).body ((flag true).followedBy (site true)).body)

/-- The fixed one/two-site dispatcher after reading the common suffix size. -/
def dispatch : FiniteRoutine Port := (site false).followedBy optionalSite

/-- The entire fixed loader from binary geometry and raw incident link streams. -/
def loader : FiniteRoutine Port := readSize.followedBy dispatch

/-- Record the optional-site bit and advance the public literal pointer past it. -/
def marked (s : Stacks Port) (b : Bool) (tail : List Bool) : Stacks Port :=
  Function.update (Function.update s metadata tail) secondFlag (b :: s secondFlag)

/-- Result after staging all real-owner virtual blocks. The saved presence bit chooses
exactly the same validation banks later. -/
def ownerOutput (a : Fields d e w) (v : Word d) (other : Option (Word d))
    (tail rest : List Bool) (s : Stacks Port) : Stacks Port :=
  match other with
  | none => marked (siteOutput false a v (false::tail) rest s) false tail
  | some u =>
    let first := siteOutput false a v (true :: (Evaluator.InputBank.fieldBits (wordBits u) ++ tail))
      (rowBits a u ++ rest) s
    siteOutput true a u tail rest (marked first true (Evaluator.InputBank.fieldBits (wordBits u) ++ tail))

/-- One virtual block's total setup time, including arbitrary bytes in the closed array. -/
def siteTime (d e w bytes : ℕ) := geometryTime d w (2^e) bytes + rowTime w (comparisonSize d e w)

/-- Number of virtual banks physically served by an owner. -/
def lanes (other : Option (Word d)) : ℕ := if other.isSome then 2 else 1

/-- The dispatcher reads the real public bit at the current metadata position. Primary
and secondary fields are consumed in order, with exactly two instructions for the branch
and the retained flag bit. -/
theorem dispatch_runs (a : Fields d e w) (v : Word d) (other : Option (Word d)) (s : Stacks Port)
    (tail rest : List Bool)
    (hi : s metadata = Evaluator.InputBank.fieldBits (wordBits v) ++ (secondId other ++ tail))
    (hs : s source = ownerBits a v other ++ rest) (hw : (s widthSource).length = w)
    (hH : (s bucket).length = 2^e) (hc : (s .suffixSize).length = comparisonSize d e w)
    (hm : s (.work .count) = []) (ht : s (.work .tmp) = []) (hz : ∀ b i, s (.post b i) = []) :
    dispatch.Runs (lanes other * siteTime d e w (s closedBlock).length + 2) s
      (ownerOutput a v other tail rest s) := by
  cases other with
  | none =>
    let f := siteOutput false a v (false :: tail) rest s
    have rf := site_runs false a v s (false :: tail) rest (by simpa [secondId] using hi)
      (by simpa [ownerBits] using hs) hw hH hc hm ht (hz false)
    have hmeta := (siteOutput_frame false a v (false::tail) rest s).1
    have put : (flag false).Runs 1 (Function.update f metadata tail) (marked f false tail) :=
      Routine.runs_push secondFlag false _
    have ro := Routine.runs_popCase_false metadata (Routine.halt false) (flag false).body
      ((flag true).followedBy (site true)).body hmeta put
    simpa only [dispatch, lanes, Option.isSome_none, Bool.false_eq_true, ite_false, one_mul, siteTime,
      ownerOutput, optionalSite, f] using rf.followedBy (show optionalSite.Runs 2 f (marked f false tail) from ro)
  | some u =>
    let publicTail := Evaluator.InputBank.fieldBits (wordBits u) ++ tail
    let f := siteOutput false a v (true :: publicTail) (rowBits a u ++ rest) s
    let mid := marked f true publicTail
    have rf := site_runs false a v s (true :: publicTail) (rowBits a u ++ rest)
      (by simpa [secondId,publicTail] using hi) (by simpa [ownerBits,List.append_assoc] using hs)
      hw hH hc hm ht (hz false)
    obtain ⟨hmeta,hsrc,hwidth,hbucket,hsize,hblock,hwork,hpost⟩ :=
      siteOutput_frame false a v (true :: publicTail) (rowBits a u ++ rest) s
    have put : (flag true).Runs 1 (Function.update f metadata publicTail) mid :=
      Routine.runs_push secondFlag true _
    have second := site_runs true a u mid tail rest (by simp [mid,marked,publicTail]) hsrc
      ((congrArg List.length hwidth).trans hw) ((congrArg List.length hbucket).trans hH)
      ((congrArg List.length hsize).trans hc) ((hwork .count).trans hm) ((hwork .tmp).trans ht)
      (fun i => (hpost i).trans (hz true i))
    have hb : mid closedBlock = s closedBlock := hblock
    rw [hb] at second
    have branch := Routine.runs_popCase_true metadata (Routine.halt false) (flag false).body
      ((flag true).followedBy (site true)).body hmeta (put.followedBy second)
    have together := rf.followedBy (show optionalSite.Runs _ f _ from branch)
    let D := siteTime d e w (s closedBlock).length
    change dispatch.Runs (2*D+2) s (siteOutput true a u tail rest mid)
    rw [show 2*D+2 = D+(1+D+1) by omega]
    exact together

/-- Bank with the consumed size field and its decoded tally. -/
def sized (s : Stacks Port) (L : ℕ) (tail : List Bool) : Stacks Port :=
  Function.update (Function.update s metadata tail) .suffixSize (List.replicate L true)

/-- Complete execution from the compact metadata and actual interior links, before the
sorter verifies the independently assigned records and messages. -/
theorem loader_runs (n : ℕ) (a : Fields d e w) (v : Word d) (other : Option (Word d)) (s : Stacks Port)
    (tail rest : List Bool) (fit : comparisonSize d e w ≤ n)
    (hi : s metadata = metadataBits n e w v other ++ tail) (hs : s source = ownerBits a v other ++ rest)
    (hw : (s widthSource).length = w) (hH : (s bucket).length = 2^e) (hc : s .suffixSize = [])
    (hb : s (.entry (.inl .bits)) = []) (hh : s (.entry (.inl .high)) = [])
    (htmp : s (.entry (.inl .scratch)) = []) (hm : s (.work .count) = [])
    (ht : s (.work .tmp) = []) (hz : ∀ b i, s (.post b i) = []) :
    let suffix := Evaluator.InputBank.fieldBits (wordBits v) ++ (secondId other ++ tail)
    let mid := sized s (comparisonSize d e w) suffix
    ∃ t ≤ 7*comparisonSize d e w + 9*Nat.clog 2 (n+1)+3 +
      (lanes other * siteTime d e w (s closedBlock).length + 2),
      loader.Runs t s (ownerOutput a v other tail rest mid) := by
  intro suffix mid
  obtain ⟨t,htime,parsed⟩ := readSize_runs n d e w fit s suffix
    (by simpa [suffix,metadataBits,List.append_assoc] using hi) hb hh htmp hc
  have raw := dispatch_runs a v other mid tail rest (by simp [mid,sized,suffix]) hs hw hH
    (by simp [mid,sized]) hm ht (fun b i => by simpa [mid,sized] using hz b i)
  exact ⟨_,Nat.add_le_add_right htime _,parsed.followedBy raw⟩

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionPinsLayout

/-! # The public layout and register invariant for §11's secondary pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

/-- Physical dimensions and addresses used in the pin loops. -/
structure Layout where
  /-- Calling team number. -/
  team : ℕ
  /-- Number of teams in the layout. -/
  teams : ℕ
  /-- Number of processors per team. -/
  processors : ℕ
  /-- Bit width of a literal field. -/
  literal : ℕ
  /-- Bit width of a link field. -/
  link : ℕ
  /-- Number of genuine index bits. -/
  width : ℕ
  /-- Base of the substituted array. -/
  ibase : ℕ
  /-- Base of the copied live index. -/
  hbase : ℕ
  /-- Base of the public reference index. -/
  starbase : ℕ

/-- Distance to the second literal field within a processor. -/
def Layout.offset (L : Layout) : ℕ := L.literal + (L.teams - 1) * L.link

/-- Physical distance between successive processors. -/
def Layout.stride (L : Layout) : ℕ := L.offset + L.literal

/-- Total number of flat secondary pin positions. -/
def Layout.count (L : Layout) : ℕ := L.processors * L.literal

/-- Positions at which an independent substitution bit is chosen. -/
def Layout.active (L : Layout) (x : ℕ) : Prop := L.team = 0 ∧ x < L.width

/-- The ordinary public frame fields read by the initialization code. -/
structure Frame (L : Layout) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Field zero holds the caller's team number. -/
  team : frameField pub mem 0 = L.team
  /-- Field one holds the number of teams. -/
  teams : frameField pub mem 1 = L.teams
  /-- Field two holds the processor count. -/
  processors : frameField pub mem 2 = L.processors
  /-- Field three holds the literal width. -/
  literal : frameField pub mem 3 = L.literal
  /-- Field four holds the link width. -/
  link : frameField pub mem 4 = L.link
  /-- Field 21 holds the substitution array base. -/
  ibase : frameField pub mem 21 = L.ibase
  /-- Field 22 holds the live-copy base. -/
  hbase : frameField pub mem 22 = L.hbase
  /-- Field 23 holds the true index width. -/
  width : frameField pub mem 23 = L.width
  /-- Field 24 holds the reference index base. -/
  starbase : frameField pub mem 24 = L.starbase

/-- Numeric values of the persistent registers at flat position `x`. -/
structure Ready {w : ℕ} (L : Layout) (x : ℕ) (s : Bank w) : Prop where
  /-- Caller team in register zero. -/
  team : readings s 0 = L.team
  /-- Literal one in register one. -/
  one : readings s 1 = 1
  /-- Literal zero in register two. -/
  zero : readings s 2 = 0
  /-- Literal width in register three. -/
  literal : readings s 3 = L.literal
  /-- Processor stride in register four. -/
  stride : readings s 4 = L.stride
  /-- Second-field offset in register five. -/
  offset : readings s 5 = L.offset
  /-- Current flat cursor in register six. -/
  cursor : readings s 6 = x
  /-- Total flat position count in register seven. -/
  count : readings s 7 = L.count
  /-- Genuine index width in register eight. -/
  width : readings s 8 = L.width
  /-- Substituted-array base in register nine. -/
  ibase : readings s 9 = L.ibase
  /-- Live-copy base in register ten. -/
  hbase : readings s 10 = L.hbase
  /-- Public reference base in register eleven. -/
  starbase : readings s 11 = L.starbase

/-- Preservation of the twelve persistent registers preserves the invariant. -/
theorem Ready.congr {w : ℕ} {L : Layout} {x : ℕ} {s t : Bank w} (h : Ready L x s)
    (agree : ∀ i : Reg, i.val < 12 → readings t i = readings s i) : Ready L x t :=
  ⟨(agree 0 (by decide)).trans h.team, (agree 1 (by decide)).trans h.one,
   (agree 2 (by decide)).trans h.zero, (agree 3 (by decide)).trans h.literal,
   (agree 4 (by decide)).trans h.stride, (agree 5 (by decide)).trans h.offset,
   (agree 6 (by decide)).trans h.cursor, (agree 7 (by decide)).trans h.count,
   (agree 8 (by decide)).trans h.width, (agree 9 (by decide)).trans h.ibase,
   (agree 10 (by decide)).trans h.hbase, (agree 11 (by decide)).trans h.starbase⟩

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAAdvice

/-! # Copying one literal advice bit per processor to a consecutive array -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Read the literal geometry and the destination directory from the true
scratch frame. One word at the designated offset is consumed per processor. -/
def literalAdviceSetup : Code := .block [
  readFrame 30 62 63 1, readFrame 31 62 63 2, readFrame 32 62 63 3, readFrame 33 62 63 4,
  readFrame 34 62 63 26, readFrame 35 62 63 27, readFrame 36 62 63 28,
  .constant 39 0, .constant 40 1, .constant 41 2, requireLt 34 32, .ifLt 31 35 .reject .nop,
  .binary .sub 38 30 40, .binary .mul 38 38 33, .binary .mul 37 32 41, .binary .add 38 38 37]

/-- Read the selected literal bit of the current processor, test its Boolean
word encoding and store the word at its consecutive advice-array address. -/
def literalAdviceBit : Code := .block [
  .binary .mul 42 39 38, .binary .add 42 42 34, .load 43 42, requireLt 43 41,
  .binary .add 44 36 39, .store 44 43, .binary .add 39 39 40]

/-- The finite startup fragment that copies strided program advice into
contiguous addressed memory for the entry-circuit reader. -/
def readLiteralAdvice : Code := .seq literalAdviceSetup (.whileLt 39 35 literalAdviceBit)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACallInversion

/-! # Inverting private call instructions and directory tests -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- A successful structured sequence has a split into its exact component histories. -/
theorem seq_split {a b : Code} {s m es t mt}
    (h : Runs pub macros (.seq a b) s m es t mt) :
    ∃ gs u mu hs, es = gs ++ hs ∧ Runs pub macros a s m gs u mu ∧ Runs pub macros b u mu hs t mt := by
  cases h with
  | atom ha _ _ => cases ha
  | seq first second => exact ⟨_,_,_,_,rfl,first,second⟩

/-- The equality test consumes exactly one tick and runs its actual branch. -/
theorem eq_split {x y : Reg} {a b : Code} {s m es t mt}
    (h : Runs pub macros (.ifEq x y a b) s m es t mt) :
    ∃ gs, es = tick w :: gs ∧ Runs pub macros (if s x = s y then a else b) s m gs t mt := by
  cases h with
  | atom ha _ _ => cases ha
  | ifEq hr => exact ⟨_,rfl,hr⟩

/-- Running the private-call opcode neither writes memory nor alters its bank.
It records exactly one accepting path of the addressed private computation. -/
theorem private_iff {j : Macro} {a l : Reg} {s m es t mt} :
    Runs pub macros (.call j a l) s m es t mt ↔
      let act : TeamTranscript.Action (Word w) := .burst (s a).val (s l).val
      (s a).val + (s l).val ≤ 2^w ∧ t = s ∧ mt = m ∧ ∃ o : Outcome,
        macros j (TeamRAM.previous m act) o.1 = some o.2 ∧
        es = [⟨act, TeamRAM.previous m act, o.1, o.2⟩] := by
  dsimp only
  constructor
  · intro run
    cases run with
    | @atom _ _ _ act t sign bits _ ha hs =>
      simp only [Code.atom, TeamRAM.Instr.action] at ha
      split at ha
      next fits =>
        cases Option.some.inj ha
        simp only [TeamRAM.Instr.advance, Code.atom, TeamRAM.previous, List.length_ofFn,
          ite_true, Option.map_eq_some_iff] at hs
        obtain ⟨o,ho,h⟩ := hs
        cases h
        exact ⟨fits,rfl,rfl,⟨bits,_⟩,ho,rfl⟩
      next => contradiction
  · rintro ⟨fits,rfl,rfl,⟨bits,sign⟩,ho,rfl⟩
    apply Runs.atom rfl
    · simp [Code.atom, TeamRAM.Instr.action, fits]
    · simp [Code.atom, TeamRAM.Instr.advance, TeamRAM.previous] at ho ⊢
      exact ho

/-- For a true guard a returned loop trace splits into one body and its tail. -/
theorem while_next {x y : Reg} {body : Code} {s m es t mt}
    (run : Runs pub macros (.whileLt x y body) s m es t mt) (guard : s x < s y) :
    ∃ gs u mu hs, es = tick w :: (gs ++ hs) ∧ Runs pub macros body s m gs u mu ∧
      Runs pub macros (.whileLt x y body) u mu hs t mt := by
  cases run with
  | atom ha _ _ => cases ha
  | whileDone => contradiction
  | whileStep _ first tail => exact ⟨_,_,_,_,rfl,first,tail⟩

/-- A false guard ends the loop immediately with a single unsigned tick. -/
theorem while_last {x y : Reg} {body : Code} {s m es t mt}
    (run : Runs pub macros (.whileLt x y body) s m es t mt) (guard : ¬ s x < s y) :
    es = [tick w] ∧ t = s ∧ mt = m := by
  cases run with
  | atom ha _ _ => cases ha
  | whileDone => exact ⟨rfl,rfl,rfl⟩
  | whileStep => contradiction

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionPinsEffects

/-! # Store and choice effects of the pin preparation loop -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0079 (deterministic_atom_bits)

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Deterministic native fragments have empty choice strings. -/
theorem noChoices {c s m es t mt} (r : Runs pub macros c s m es t mt)
    (h : c.deterministic = true) : es.flatMap TeamRAM.Event.choices = [] := by
  induction r with
  | atom _ _ hs => simp [deterministic_atom_bits h hs]
  | seq _ _ a b =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    simp [a ha, b hb]
  | ifEq _ ih | ifLt _ ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    simp [tick, ih (by split <;> assumption)]
  | choose => contradiction
  | whileDone => rfl
  | whileStep _ _ _ a b => simp [tick, a h, b h]

/-- All twelve persistent register words are unchanged. -/
def SamePrefix (s t : Bank w) : Prop := ∀ i : Reg, i.val < 12 → t i = s i

/-- Straight-line suffix of the real-index branch, once the live word has been fetched. -/
def realTail : Code := .block [.binary .add 16 10 6, .store 16 14,
  .choose (.copy 15 1) (.copy 15 2)]

/-- Write the substituted value, then increment the loop cursor. -/
def stepTail : Code := .block [.binary .add 16 9 6, .store 16 15, .binary .add 6 6 1]

/-- The real branch writes the physical input word to the live-column array and makes
exactly one private guess, recording it in register 15. -/
theorem realTail_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (b : Bool) :
    ∃ es t, Runs pub macros realTail s m es t (Function.update m (s 10+s 6).val (s 14)) ∧
      traceCost es = 4 ∧ es.flatMap TeamRAM.Event.choices = [b] ∧ SamePrefix s t ∧
      t 15 = (if b then s 1 else s 2) := by
  let z := effect b s m realTail
  have rr := effect_runs pub macros b s m realTail (by decide)
  refine ⟨z.trace, z.bank, ?_, ?_, ?_, ?_, ?_⟩
  · cases b <;> simpa [z, realTail, Code.block, effect, BinaryOp.eval, Function.update] using rr
  · cases b <;> rfl
  · cases b <;> rfl
  · intro i hi
    have h16 : i ≠ 16 := by intro e; subst i; omega
    have h15 : i ≠ 15 := by intro e; subst i; omega
    cases b <;> simp [z, realTail, Code.block, effect, h16, h15]
  · cases b <;> simp [z, realTail, Code.block, effect, Function.update]

/-- The common suffix changes exactly the designated scratch entry and the cursor in the
persistent register prefix. The increment is the native word addition. -/
theorem stepTail_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    ∃ es t, Runs pub macros stepTail s m es t (Function.update m (s 9+s 6).val (s 15)) ∧
      traceCost es = 3 ∧ es.flatMap TeamRAM.Event.choices = [] ∧
      SamePrefix (Function.update s 6 (s 6+s 1)) t := by
  let z := effect false s m stepTail
  have rr := effect_runs pub macros false s m stepTail (by decide)
  refine ⟨z.trace, z.bank, ?_, rfl, rfl, ?_⟩
  · simpa [z, stepTail, Code.block, effect, BinaryOp.eval, Function.update] using rr
  · intro i hi
    have h16 : i ≠ 16 := by intro e; subst i; omega
    by_cases he : i = 6 <;> simp [z, stepTail, Code.block, effect, BinaryOp.eval, he, h16]

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAMEvaluate

/-!
# Native evaluation of an advised bit circuit on a residue-entry query

The RAM fixes its code independently of every field, length and advice word.
Correctness includes arbitrary shared gate references and all gate-free outputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- Six native operand words for the selected bit verifier. -/
def frame (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) : Frame :=
  ⟨k,v,advice,base,address base c.output,u⟩

/-- Memory supplies the compiled gate records packed in consecutive words. -/
def hasAdvice (m : Memory w) (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) : Prop :=
  let data := adviceData (w := w) (List.ofFn (rows base c.program))
  ∀ i : Fin data.length, m (advice+i.val) = data[i.val]

/-- Each of the six operands and the compiled advice fit, so the gate reader
reaches the designated value after the two complete loops. Its count of ordinary
instructions is exact for each private tape, independently of its bits. -/
theorem evaluate_stores_preserves (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) (y : Fin v → Bool) (s : Bank w) (m : Memory w)
    (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
    (hx : queryLoaded m base x) (ha : hasAdvice m base advice c) :
    ∃ z mz, Exact pub macros evaluate s m (List.ofFn y) (6*v+14*k+11) z mz ∧
      z 42 = wordBit w (c.eval (Sum.elim x y)) ∧ z 38 = 1 ∧
      Knows base x y (c.program.run (Sum.elim x y)) mz ∧
      ∀ a, a < base+2+u ∨ gateBase base u v+k ≤ a → mz a = m a := by
  let d := frame base advice c
  let bs := List.ofFn y
  let rs := List.ofFn (rows base c.program)
  let start := base + 2 + u
  let dest := gateBase base u v
  have hspace : dest + k ≤ advice := hf.1
  have hlimit : advice + 3*k < 2^w := hf.2
  have hword : 1 < 2^w := by dsimp only [dest,gateBase] at hspace; omega
  let e := effect false s m setup
  obtain ⟨hstable,hcursor,hcounter,hmem,htrace⟩ := setup_effect d s m hs
  have hsetup : Exact pub macros setup s m [] 6 e.bank m :=
    ⟨e.trace, by simpa only [hmem] using setup_runs pub macros s m, htrace⟩
  obtain ⟨t,hrguess,ht,hc⟩ := guess_loop pub macros d bs e.bank m 0 start hstable hcounter hcursor
    (by simp [d,frame,bs]) (by dsimp only [d,frame,dest,gateBase] at *; omega)
    (by simp [bs,start]; dsimp only [dest,gateBase] at hspace; omega)
  let mt := putBits m start bs
  let t₁ := Function.update t (41 : Reg) (t 39)
  let t₂ := Function.update t₁ (42 : Reg) (t₁ 34)
  have cp₁ : Exact pub macros (.copy 41 39) t mt [] 1 t₁ mt :=
    ⟨_, Runs.localStep mt rfl rfl, by simp [TraceOK,tick]⟩
  have cp₂ : Exact pub macros (.copy 42 34) t₁ mt [] 1 t₂ mt :=
    ⟨_, Runs.localStep mt rfl rfl, by simp [TraceOK,tick]⟩
  have ht₂ : d.stable t₂ := by
    rcases ht with ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅⟩,h₆,h₇⟩
    simp [Frame.stable, Frame.loaded, t₂, t₁, Function.update,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇]
  have hi₂ : t₂ 41 = word w 0 := by simp [t₂,t₁,Function.update,ht.2.2]
  have hc₂ : t₂ 40 = word w dest := by simpa [t₂,t₁,Function.update,dest,gateBase,start,bs] using hc
  have hp₂ : t₂ 42 = word w advice := by simpa [t₂,t₁,Function.update] using (show t 34 = word w advice from ht.1.2.2.1)
  have hrows : loadedRows mt advice rs := by
    apply loadedRows_congr _ _ (fun j hj => putBits_outside m start bs j (Or.inr (by
      simp [bs,start]; dsimp only [dest,gateBase] at hspace; omega)))
    apply loadedRows_of_packed m advice rs ha
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    have h := rows_addresses base c.program i
    change _ < dest+k ∧ _ < dest+k at h
    exact ⟨h.1.trans_le (by omega),h.2.trans_le (by omega)⟩
  obtain ⟨z,hgate,hz⟩ := gate_loop pub macros d rs t₂ mt 0 dest advice ht₂ hi₂ hc₂ hp₂
    (by simp [rs,d,frame]) (by dsimp only [d,frame]; omega) (by simpa [rs] using hspace)
    (by simpa [rs] using hlimit) hrows
  let mz := putRows mt dest rs
  let z' := Function.update z (42 : Reg) (mz (z 36).val)
  have hload : Exact pub macros (.load 42 36) z mz [] 1 z' mz :=
    ⟨_,Runs.load pub macros _ _ z mz,by simp [TraceOK]⟩
  have full := hsetup.seq (hrguess.seq (cp₁.seq (cp₂.seq (hgate.seq hload))))
  refine ⟨z',mz,?_,?_,?_,?_,?_⟩
  · convert full using 1 <;> simp [evaluate,Code.block,bs,rs]
    omega
  · have houtput := read_output hword (putBits_knows m base x y hx) c
    have haddr := address_lt base c.output
    have hreg : z 36 = word w (address base c.output) := hz.1.2.2.2.2.1
    rw [show z' 42 = mz (z 36).val by simp [z'], hreg, word_val _ _ (by change _ < dest+k at haddr; omega)]
    exact (congrFun (putRows_typed mt base c.program) _).trans houtput
  · simp [z',hz.2.1]
  · change Knows base x y _ (putRows mt (gateBase base u v) (List.ofFn (rows base c.program)))
    rw [putRows_typed]
    exact executeGates_correct hword (putBits_knows m base x y hx) c.program

  · intro a ha
    change putRows mt dest rs a = m a
    rw [putRows_outside mt dest rs a (by simp [dest,rs,gateBase] at *; omega)]
    exact putBits_outside m start bs a (by simp [start,bs,gateBase] at *; omega)

/-- Normal execution materializes every shared input and output wire, including
those read by a subsequent multi-output decoder. -/
theorem evaluate_stores (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) (y : Fin v → Bool) (s : Bank w) (m : Memory w)
    (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
    (hx : queryLoaded m base x) (ha : hasAdvice m base advice c) :
    ∃ z mz, Exact pub macros evaluate s m (List.ofFn y) (6*v+14*k+11) z mz ∧
      z 42 = wordBit w (c.eval (Sum.elim x y)) ∧ z 38 = 1 ∧
      Knows base x y (c.program.run (Sum.elim x y)) mz := by
  obtain ⟨z,mz,r,b,one,values,_⟩ := evaluate_stores_preserves pub macros base advice c x y s m hf hs hx ha
  exact ⟨z,mz,r,b,one,values⟩

/-- Normal evaluation returns the circuit's selected output in register 42. -/
theorem evaluate_checked (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) (y : Fin v → Bool) (s : Bank w) (m : Memory w)
    (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
    (hx : queryLoaded m base x) (ha : hasAdvice m base advice c) :
    ∃ z mz, Exact pub macros evaluate s m (List.ofFn y) (6*v+14*k+11) z mz ∧
      z 42 = wordBit w (c.eval (Sum.elim x y)) ∧ z 38 = 1 := by
  obtain ⟨z,mz,run,answer,one,_⟩ := evaluate_stores pub macros base advice c x y s m hf hs hx ha
  exact ⟨z,mz,run,answer,one⟩

/-- A verifier returning one passes the guard and the physical program accepts
after precisely the advertised number of ticks. -/
theorem reader_accepts (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) (y : Fin v → Bool) (s : Bank w) (m : Memory w)
    (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
    (hx : queryLoaded m base x) (ha : hasAdvice m base advice c) (hy : c.eval (Sum.elim x y) = true) :
    ∃ es, TeamRAM.execute (machine.fetch pub macros) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es ∧
      TraceOK es (List.ofFn y) (ticks k v) := by
  obtain ⟨z,mz,⟨es,run,htr⟩,hz,hone⟩ := evaluate_checked pub macros base advice c x y s m hf hs hx ha
  have accept : z 42 = z 38 := by rw [hz,hone,hy]; rfl
  have ok : Runs pub macros (.ifEq 42 38 .nop .reject) z mz [tick w,tick w] z mz :=
    .ifEq (by rw [ite_eq_left accept]; exact Runs.localStep mz rfl rfl)
  have whole : Runs pub macros reader s m (es++[tick w,tick w]) z mz := .seq run ok
  have finalTrace : TraceOK [tick w,tick w] [] 2 := by simp [TraceOK,tick]
  exact ⟨_,whole.execute,by simpa [ticks,Nat.add_assoc] using htr.append finalTrace⟩

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionPinsPositive

/-! # Signs of the physical pin-handling branches -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Assembly whose returning instructions always contribute sign plus, even along private bit choices. -/
def Code.positive : Code → Bool
  | .call .. | .sign true => false
  | .seq a b | .choose a b | .ifEq _ _ a b | .ifLt _ _ a b => a.positive && b.positive
  | .whileLt _ _ a => a.positive
  | _ => true

private theorem positive_atom {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s t : Bank w} {c : Code} {sgn : TeamRAM.Sign} {bs : List Bool} {old : List (Word w)}
    (hn : c.positive = true) (hc : c.isAtom = true)
    (ha : (c.atom pub macros s).advance bs old = some (t,sgn)) : sgn = .plus := by
  cases c <;> simp only [Code.positive, Code.isAtom, Bool.false_eq_true] at hc hn <;> try contradiction
  all_goals simp only [Code.atom] at ha
  case' binary => split at ha
  case' sign b => cases b <;> simp only [Code.positive, Bool.false_eq_true] at hn
  all_goals
    cases bs <;> cases old with
    | nil => simp_all [TeamRAM.Instr.advance]
    | cons a «as» => cases «as» <;> simp_all [TeamRAM.Instr.advance]

/-- Every recorded event of positive assembly contributes the multiplicative unit to its path weight. -/
theorem Runs.positive {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt c} (r : Runs pub macros c s m es t mt) (hn : c.positive = true) :
    ∀ e ∈ es, e.sign = .plus := by
  induction r with
  | atom hc _ ha => simpa using positive_atom hn hc ha
  | seq _ _ a b =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hn
    exact fun e he => (List.mem_append.mp he).elim (a ha e) (b hb e)
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hn
    have h := ih (by split <;> assumption)
    simp_all [tick, choiceTick]
  | whileDone => simp [tick]
  | whileStep _ _ _ a b =>
    have h := a hn
    have j := b hn
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · exact (List.mem_append.mp he).elim (h e) (j e)

namespace Pins

/-- All chronological events in the preparation branch have positive sign. The fresh
guess for each index bit contributes unit weight. -/
theorem preparePins_positive {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt} (r : Runs pub macros preparePins s m es t mt) : ∀ e ∈ es, e.sign = .plus :=
  r.positive (by decide)

/-- All chronological events in the live-index equality test contribute unit weight. -/
theorem identityPins_positive {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt} (r : Runs pub macros checkIdentityPins s m es t mt) : ∀ e ∈ es, e.sign = .plus :=
  r.positive (by decide)

end Pins

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionCost

/-! # Sparse iteration cost for the physical interval directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

/-- Charge each successful iteration separately. In the public directory an unrelated
range has constant cost, even if its width is large. -/
theorem loop_runs {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    (cursor bound : Reg) (body : Code) (hi : ℕ) (cost : ℕ → ℕ) (Inv : ℕ → Bank w → Memory w → Prop)
    (fields : ∀ i s m, Inv i s m → (s cursor).val = i ∧ (s bound).val = hi)
    (step : ∀ i < hi, ∀ s m, Inv i s m → ∃ es t mt, Runs pub macros body s m es t mt ∧
      Inv (i+1) t mt ∧ traceCost es ≤ cost i)
    (i : ℕ) (start : i ≤ hi) (s : Bank w) (m : Memory w) (init : Inv i s m) :
    ∃ es t mt, Runs pub macros (.whileLt cursor bound body) s m es t mt ∧
      Inv hi t mt ∧ traceCost es ≤ (∑ j ∈ Finset.Ico i hi, (cost j+1)) + 1 := by
  obtain ⟨hx,hy⟩ := fields i s m init
  by_cases he : i = hi
  · rw [he] at init ⊢
    exact ⟨_,s,m,.whileDone (show ¬ (s cursor).val < (s bound).val by omega),init,by simp [traceCost,tick,
      VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra]⟩
  · have hlt : i < hi := by omega
    obtain ⟨es,t,mt,r,inv,hc⟩ := step i hlt s m init
    obtain ⟨fs,z,mz,rest,last,hc'⟩ := loop_runs cursor bound body hi cost Inv fields step (i+1) hlt t mt inv
    refine ⟨_,z,mz,.whileStep (show (s cursor).val < (s bound).val by omega) r rest,last,?_⟩
    change 1 + traceCost (es ++ fs) ≤ _
    rw [cost_append, Finset.sum_eq_sum_Ico_succ_bot hlt]
    omega
termination_by hi-i

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyBits

/-! # Native little-endian packing of broadcast subtotal bits

Registers 50 through 53 contain the first bit address, word count, bits per
word, and first destination address. Register 63 contains one. The fragment
consumes consecutive one-word bits, advances both cursors, and verifies the
encoding and machine width on the actual instruction path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits
open scoped Fin.CommRing

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK effect effect_runs)

/-- Consume one Boolean digit and advance its address, power of two, and position. -/
def digitUpdate : Code := .block [.binary .mul 60 59 57, .binary .add 56 56 60,
  .binary .add 57 57 57, .binary .add 50 50 63, .binary .add 55 55 63]

/-- Read and reject a nonbinary digit before arithmetic uses it. -/
def bitBody : Code := .seq (.load 59 50) (.ifLt 63 59 .reject digitUpdate)

/-- Start a subtotal with zero bits, accumulator zero, and place value one. -/
def startWord : Code := .block [.constant 55 0, .constant 56 0, .copy 57 63]

/-- Store the packed word and advance the destination and completed-word counter. -/
def finishWord : Code := .block [.store 53 56, .binary .add 53 53 63, .binary .add 54 54 63]

/-- Pack one word from its low bit upwards. -/
def wordBody : Code := .seq startWord (.seq (.whileLt 55 52 bitBody) finishWord)

/-- For positive width test the highest requested place value. Shifting beyond the
physical word width gives zero, which rejects. Zero requested bits always fit. -/
def widthGuard : Code := .seq (.constant 60 0) (.ifEq 52 60 .nop
  (.seq (.binary .sub 61 52 63) (.seq (.binary .shiftLeft 61 63 61)
    (.ifEq 61 60 .reject .nop))))

/-- Validate the width and pack every claimed subtotal. -/
def pack : Code := .seq widthGuard (.seq (.constant 54 0) (.whileLt 54 51 wordBody))

/-- Bits laid out consecutively in the physical input memory, one full word each. -/
def BitsAt {w : ℕ} (m : Memory w) : ℕ → List Bool → Prop
  | _, [] => True
  | p, b :: bs => (m p).val = b.toNat ∧ BitsAt m (p+1) bs

/-- Register bank agreement outside a finite list of destinations. -/
def Preserves {w : ℕ} (d : List Reg) (s t : Bank w) : Prop := ∀ i ∉ d, t i = s i

/-- Word registers touched by the digit loop. -/
def digitScratch : List Reg := [50,55,56,57,59,60]

/-- Word registers touched by the complete packing fragment. -/
def scratch : List Reg := [50,53,54,55,56,57,59,60,61]

/-- Untouched registers are preserved across a sequence of instructions. -/
theorem Preserves.trans {w : ℕ} {d : List Reg} {s t z : Bank w}
    (h : Preserves d s t) (h' : Preserves d t z) : Preserves d s z :=
  fun i hi => (h' i hi).trans (h i hi)

private theorem word_eq {w a : ℕ} (x : Word w) (h : x.val = a) : x = word w a := by
  rw [← h]
  exact Fin.ext (word_val w _ x.isLt).symm

/-- One legal bit consumes seven native ticks. Arithmetic takes place in words,
so the last doubling may wrap without altering the accumulated result. -/
theorem bitBody_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (b : Bool) (hone : (s 63).val = 1)
    (hb : (m (s 50).val).val = b.toNat) :
    ∃ es t, Runs pub mac bitBody s m es t m ∧ TraceOK es [] 7 ∧ Preserves digitScratch s t ∧
      t 50 = s 50+1 ∧ t 55 = s 55+1 ∧ t 56 = s 56 + word w b.toNat * s 57 ∧ t 57 = s 57+s 57 := by
  let u := Function.update s (59 : Reg) (m (s 50).val)
  let e := effect false u m digitUpdate
  have h63 : s 63 = 1 := word_eq _ hone
  have h59 : m (s 50).val = word w b.toNat := word_eq _ hb
  have hle : ¬ u 63 < u 59 := by
    change ¬ (u 63).val < (u 59).val
    cases b <;> simp [u, hone, hb]
  have update := effect_runs pub mac false u m digitUpdate (by decide)
  have hm : e.mem = m := rfl
  change Runs pub mac digitUpdate u m e.trace e.bank e.mem at update
  rw [hm] at update
  have step := Runs.seq (Runs.load pub mac 59 50 s m)
    (Runs.ifLt (a := .reject) (x := 63) (y := 59) (b := digitUpdate)
      (s := u) (by simpa only [ite_eq_right hle] using update))
  refine ⟨_,e.bank,step,?_,?_,?_⟩
  · simp [e, digitUpdate, Code.block, effect, TraceOK, tick]
  · intro i hi
    simp only [digitScratch,List.mem_cons,not_or] at hi
    simp [e,digitUpdate,Code.block,effect,u,Function.update,hi]
  · simp [e,digitUpdate,Code.block,effect,u,Function.update,BinaryOp.eval,h63,h59]

/-- The digit loop at an arbitrary current position adds the natural value of the
remaining little-endian bits times the current place. It performs no writes. -/
theorem bitLoop_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bs : List Bool) {p j width : ℕ}
    (hp : (s 50).val = p) (hj : (s 55).val = j) (hw : (s 52).val = width) (hone : (s 63).val = 1)
    (hlen : j+bs.length = width) (hfit : p+bs.length < 2^w) (hbits : BitsAt m p bs) :
    ∃ es t, Runs pub mac (.whileLt 55 52 bitBody) s m es t m ∧ TraceOK es [] (8*bs.length+1) ∧
      Preserves digitScratch s t ∧ (t 50).val = p+bs.length ∧
      t 56 = s 56 + s 57 * word w (VPVNP.TapeWord.value bs) := by
  induction bs generalizing s p j with
  | nil =>
    have heq : s 55 = s 52 := Fin.ext (by simp_all)
    refine ⟨_,s,.whileDone (by simp [heq]),?_,(fun _ _ => rfl),by simpa using hp,?_⟩
    · simp [TraceOK,tick]
    · simp [VPVNP.TapeWord.value]
  | cons b bs ih =>
    obtain ⟨hb,hrest⟩ := hbits
    obtain ⟨es,t,run,htrace,hpres,hp',hj',ha',hv'⟩ := bitBody_runs pub mac s m b hone (hp ▸ hb)
    have hval1 : (1 : Word w).val = 1 := by
      rw [← show s 63 = 1 from word_eq _ hone,hone]
    have hp'' : (t 50).val = p+1 := by
      rw [hp', Fin.val_add_eq_of_add_lt (by simp only [hp,hval1]; simp at hfit; omega), hp,hval1]
    have hj'' : (t 55).val = j+1 := by
      have hbound : width < 2^w := hw ▸ (s 52).isLt
      rw [hj', Fin.val_add_eq_of_add_lt (by simp only [hj,hval1]; simp at hlen; omega),hj,hval1]
    have hguard : s 55 < s 52 := by
      change (s 55).val < (s 52).val
      simp only [List.length_cons] at hlen
      omega
    obtain ⟨fs,z,next,hft,hpZ,hptr,hacc⟩ := ih t hp'' hj'' ((congrArg Fin.val (hpres 52 (by decide))).trans hw)
      ((congrArg Fin.val (hpres 63 (by decide))).trans hone) (by simp at hlen; omega)
      (by simp at hfit; omega) hrest
    refine ⟨_,z,.whileStep hguard run next,?_, hpres.trans hpZ, ?_, ?_⟩
    · have he : 7+(8*bs.length+1)+1 = 8*(b::bs).length+1 := by simp; omega
      simpa only [he, List.nil_append] using (htrace.append hft).cons_tick
    · simp only [List.length_cons]; omega
    · rw [hacc,ha',hv']
      rw [VPVNP.TapeWord.value, DiagonalResidueRAM.word_add,
        show word w (2 * VPVNP.TapeWord.value bs) = word w 2 * word w (VPVNP.TapeWord.value bs) from Fin.ext (Nat.mul_mod ..),
        DiagonalResidueRAM.word_two]
      ring

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAMGather

/-!
# Native indirect gather of the public residue query

The advised source list contains one physical address per public query bit.
The source address is fetched before the bit at that address is read. Only
the constant bits and the consecutive query destination words are changed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA

/-- Initialize the valuation bank with its two constants and calculate the address
of the gather list immediately following the gate records. -/
def gatherSetup : Code := .block [
  .constant 38 1, .constant 39 0, .copy 40 35, .store 40 39,
  .binary .add 40 40 38, .store 40 38, .binary .add 40 40 38,
  .constant 42 3, .binary .mul 42 32 42, .binary .add 42 34 42, .copy 41 39]

/-- Gather a bit from the indicated actual shared address. -/
def gatherBody : Code := .block [
  .load 43 42, .load 44 43, .store 40 44,
  .binary .add 40 40 38, .binary .add 42 42 38, .binary .add 41 41 38]

/-- Materialize the full query using the number of bits in the installed frame. -/
def gather : Code := .seq gatherSetup (.whileLt 41 37 gatherBody)

variable {w : ℕ}

/-- Natural multiplication agrees with the machine's modular multiplication. -/
theorem word_mul (w i j : ℕ) : word w (i*j) = word w i * word w j := Fin.ext (Nat.mul_mod ..)

/-- The two constant writes at the start of the valuation bank. -/
def setConstants (m : Memory w) (base : ℕ) : Memory w :=
  Function.update (Function.update m base 0) (base+1) 1

/-- The input lists are an address stream and a canonical bit at each referenced
physical source. -/
def sourcesAt (m : Memory w) (ip : ℕ) : List (ℕ × Bool) → Prop
  | [] => True
  | (addr,b)::xs => m ip = word w addr ∧ addr < 2^w ∧ m addr = wordBit w b ∧ sourcesAt m (ip+1) xs

/-- A write outside the source and gather-list intervals preserves the input table. -/
theorem sourcesAt_update (m : Memory w) (ip : ℕ) (xs : List (ℕ × Bool)) (a : ℕ) (b : Word w)
    (h : sourcesAt m ip xs) (he : a < ip) (hs : ∀ t ∈ xs, t.1 ≠ a) :
    sourcesAt (Function.update m a b) ip xs := by
  induction xs generalizing ip with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨addr,bit⟩ := x
    obtain ⟨hh,hf,hb,ht⟩ := h
    have other := hs (addr,bit) (by simp)
    exact ⟨(Function.update_of_ne (by omega : ip ≠ a) ..).trans hh,hf,
      (Function.update_of_ne other ..).trans hb,ih _ ht (by omega) (fun t h => hs _ (by simp [h]))⟩

/-- Word effects of the gather initializer, including the actual two stores. -/
theorem gather_setup_effect (d : Frame) (s : Bank w) (m : Memory w) (hs : d.loaded s)
    (hb : d.base+1 < 2^w) :
    let e := effect false s m gatherSetup
    d.stable e.bank ∧ e.bank 40 = word w (d.base+2) ∧ e.bank 41 = 0 ∧
      e.bank 42 = word w (d.advice+3*d.gates) ∧ e.mem = setConstants m d.base ∧
      TraceOK e.trace [] 11 := by
  rcases hs with ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
  have add1 (a : ℕ) : word w a + 1 = word w (a+1) := (word_add w a 1).symm
  have mul3 (a : ℕ) : word w a * Fin.ofNat (2^w) 3 = word w (3*a) := by
    rw [Nat.mul_comm,word_mul]; rfl
  simp only [gatherSetup,Code.block,effect]
  simp [Frame.stable,Frame.loaded,Function.update, BinaryOp.eval, TraceOK,tick,setConstants,
    h₀,h₁,h₂,h₃,h₄,h₅,-word_add,word_val _ _ (show d.base<2^w by omega)]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change word w d.base + 1 + 1 = word w (d.base+2)
    rw [add1,add1]
  · rw [word_add,← mul3]
    rfl
  · change Function.update (Function.update m d.base 0) (word w d.base + 1).val 1 =
      Function.update (Function.update m d.base 0) (d.base+1) 1
    rw [add1,word_val _ _ hb]

/-- A complete indirect fetch, write and cursor advance takes six ticks and
leaves the six header operands and the two fixed constants unchanged. -/
theorem gather_body_effect (d : Frame) (s : Bank w) (m : Memory w) (hs : d.stable s)
    (start ip i a : ℕ) (b : Bool) (hstart : s 40 = word w start) (hi : s 41 = word w i)
    (hip : s 42 = word w ip) (hword : m ip = word w a) (hbit : m a = wordBit w b)
    (hsfit : start < 2^w) (hifit : ip < 2^w) (hafit : a < 2^w) :
    let e := effect false s m gatherBody
    d.stable e.bank ∧ e.bank 40 = word w (start+1) ∧ e.bank 41 = word w (i+1) ∧
      e.bank 42 = word w (ip+1) ∧ e.mem = Function.update m start (wordBit w b) ∧ TraceOK e.trace [] 6 := by
  rcases hs with ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅⟩,h₆,h₇⟩
  simp [gatherBody,Code.block,effect,Frame.stable,Frame.loaded,Function.update,BinaryOp.eval,TraceOK,tick,
    h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hstart,hi,hip,word_val _ _ hsfit,word_val _ _ hifit,word_val _ _ hafit,
    hword,hbit]

/-- Scan all query bits on true memory, maintaining the source addresses and
their values while earlier output words are written. -/
theorem gather_loop (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (d : Frame)
    (s : Bank w) (m : Memory w) (start ip i : ℕ) (xs : List (ℕ × Bool))
    (hs : d.stable s) (hstart : s 40 = word w start) (hi : s 41 = word w i) (hip : s 42 = word w ip)
    (hn : i+xs.length = d.query) (hq : d.query < 2^w) (hsrc : sourcesAt m ip xs)
    (hsep : start + xs.length ≤ ip) (hipFit : ip + xs.length < 2^w)
    (hdis : ∀ t ∈ xs, t.1 < start ∨ start+xs.length ≤ t.1) :
    ∃ t, Exact pub mac (.whileLt 41 37 gatherBody) s m [] (7*xs.length+1) t
      (putBits m start (xs.map Prod.snd)) ∧ d.stable t := by
  induction xs generalizing s m start ip i with
  | nil =>
    have he : i=d.query := by simpa using hn
    exact ⟨s,⟨[tick w],.whileDone (by simp [hi,hs.1.2.2.2.2.2,he]),by simp [TraceOK,tick]⟩,hs⟩
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    have hit : i<d.query := by simp at hn; omega
    have guard : s 41 < s 37 := by
      change (s 41).val < (s 37).val
      rw [hi,hs.1.2.2.2.2.2,word_val _ _ (hit.trans hq),word_val _ _ hq]; exact hit
    obtain ⟨ha,haf,hb,ht⟩ := hsrc
    let e := effect false s m gatherBody
    obtain ⟨hst,hst',hi',hip',hm',he⟩ := gather_body_effect d s m hs start ip i a b hstart hi hip
      ha hb (by simp at hsep hipFit; omega) (by simp at hipFit; omega) haf
    have hnext : sourcesAt e.mem (ip+1) xs := by
      rw [show e.mem = _ from hm']
      apply sourcesAt_update _ _ _ _ _ ht (by simp at hsep; omega)
      intro t ht
      have hd := hdis t (by simp [ht])
      simp only [List.length_cons] at hd; omega
    obtain ⟨t,⟨es,hr,tr⟩,hz⟩ := ih e.bank e.mem (start+1) (ip+1) (i+1) hst hst' hi' hip'
      (by simp at hn; omega) hnext (by simp at hsep; omega) (by simp at hipFit; omega)
      (fun t ht => by have hh := hdis t (by simp [ht]); simp only [List.length_cons] at hh; omega)
    have step := Runs.whileStep guard (effect_runs pub mac false s m gatherBody (by decide)) hr
    have tr' := (he.append tr).cons_tick
    refine ⟨t,⟨tick w :: (e.trace++es),?_,?_⟩,hz⟩
    · simpa only [List.map_cons,putBits,← hm'] using step
    · rw [show 7*((a,b)::xs).length+1 = 6+(7*xs.length+1)+1 by simp; omega]
      exact tr'

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteEndpointRuns

/-!
# Exact physical endpoint bounds and record-buffer preservation

A computed processor exit uses its actual register words and the candidate
already present on its incident successor port. Validation preserves every
stack of the signed instruction loop, including the records still to be sorted.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Endpoint

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamLocalClock TeamPrivateFragment

variable {w p r k a m g d : ℕ} {Q Γ : Type}

private theorem finish_ready (base : Stacks (Port r k d)) (core : Stacks (TeamLocalClock.Port r k))
    (hclock : ∀ i, base (.site (.clock i)) = core i) (payload : base .payload = [])
    (tmp : base .tmp = []) :
    base ∘ finish = Finish.bank core [] (base .outgoing) := by
  funext u
  cases u <;> first | rfl | exact hclock _ | exact payload | exact tmp

private theorem finish_site (base : Stacks (Port r k d)) (next : Stacks (Finish.Port r k))
    (clock : ∀ i, next (.clock i) = base (.site (.clock i))) (u : TeamSite.Port r k d) :
    installStacks finish base next (.site u) = base (.site u) := by
  cases u with
  | clock i => exact (installStacks_at finish_injective base next (.clock i)).trans (clock i)
  | _ => apply installStacks_outside; intro x; cases x <;> simp [finish]

/-- The Boolean condition tested by the endpoint's physical rows for the actual successor stream. -/
def valid (mode : Finish.Mode p) (last : Bool) (regs : Fin r → Word w) (elapsed : Word w)
    (candidate : List Bool) : Bool :=
  if last then mode.halted else decide ((Finish.frame mode regs elapsed).bits = candidate)

/-- At any inner-loop exit the physical sender compares its computed frame or checks finality.
It preserves *all* of the instruction loop's stacks for record closure and sorting. Its runtime
is bounded independently of the length and contents of a malformed successor guess. -/
theorem close_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (live : Option (Fin p)) (last : Bool)
    (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r) (block left elapsed max : Word w)
    (stamp bits : List Bool) (base : Stacks (Port r k (m*g)))
    (hclock : ∀ i, base (.site (.clock i)) = banks pub s (TeamTapeHandoff.chargeRegisters block left elapsed 0) max stamp i)
    (payload : base .payload = []) (tmp : base .tmp = []) :
    ∃ t ≤ (7*r+40)*(w+1), ∃ out, StackRuns (replay (code P lib)) t
      (.loop last (.close sg live),bits) base
      (finishLabel sg (valid (closeMode live) last s.reg elapsed (base .outgoing)),bits) out ∧
      ∀ i, out (.site i) = base (.site i) := by
  let mode := closeMode live
  let core := banks pub s (TeamTapeHandoff.chargeRegisters block left elapsed 0) max stamp
  have enter : StackRuns (code P lib) 1 (.loop last (.close sg live)) base (.finish sg (.enter mode last)) base :=
    .cons (.goto rfl) (.nil ..)
  have ready := finish_ready base core hclock payload tmp
  cases last with
  | true =>
    have hf := finish_run P lib sg (Finish.last_run mode (Finish.bank core [] (base .outgoing))) base ready bits
    rw [installStacks_eq finish_injective base _ (congrFun ready)] at hf
    refine ⟨_, ?_, _, (replay_segment enter bits).trans hf, fun _ => rfl⟩
    nlinarith [Nat.zero_le r, Nat.zero_le w]
  | false =>
    obtain ⟨st, hr, preserves⟩ := Finish.successor_run mode pub s block left elapsed max stamp (base .outgoing)
    have hf := finish_run P lib sg hr base ready bits
    refine ⟨_, ?_, _, (replay_segment enter bits).trans hf, fun i =>
      finish_site base st (fun u => (preserves u).trans (hclock u).symm) i⟩
    have hm := min_le_left (1+(r+2)*w) (base .outgoing).length
    nlinarith [Nat.zero_le r, Nat.zero_le w]

/-- Installed startup for any verified incoming frame gives its precise physical bank, exit and
time bound. Incoming frame decoding and dispatch do not consume any signed choice. -/
theorem predecessor_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) (fits : p ≤ 2^w) (pub : Fin k → Word w) (f : TeamTapeHandoff.Frame w r)
    (H limit max : Word w) (suffix bits : List Bool) (base : Stacks (Port r k (m*g)))
    (ready : base ∘ startup = Startup.input pub H limit max (f.bits ++ suffix)) :
    ∃ t ≤ Startup.budget r w + 1, StackRuns (replay (code P lib)) t
      (.startup last (Startup.entry p r),bits) base (afterStartup last (Startup.result p f limit),bits)
      (installStacks startup base (Startup.decoded pub f H (Startup.remaining p f limit) max suffix)) := by
  obtain ⟨t, ht, hr⟩ := Startup.run p fits pub f H limit max suffix
  exact ⟨_, by omega, startup_run P lib last hr base ready bits⟩

/-- The public first processor enters the same signed loop at the public PC in two elementary
steps. The public register bank and incident suffix are preserved. -/
theorem first_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) (pub : Fin k → Word w) (pc : Fin p) (regs : Fin r → Word w)
    (H limit max : Word w) (suffix bits : List Bool) (base : Stacks (Port r k (m*g)))
    (ready : base ∘ startup =
      Startup.decoded pub (TeamTapeHandoff.initial (packed w pc.val) regs) H limit max suffix) :
    StackRuns (replay (code P lib)) 2 (.startup last (.first pc),bits) base
      (.loop last (.clock (some false) (.enter pc)),bits) base := by
  have run := Startup.first_run pub pc regs H limit max suffix
  have installed := startup_run P lib last run base ready bits
  rw [installStacks_eq startup_injective base _ (congrFun ready)] at installed
  exact installed

end TeamSite.Endpoint

end BorderVNP
end Computability
end OAI

end
