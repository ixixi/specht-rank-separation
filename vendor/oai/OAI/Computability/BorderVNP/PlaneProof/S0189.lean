module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0180
public import OAI.Computability.BorderVNP.PlaneProof.S0111
public import OAI.Computability.BorderVNP.PlaneProof.S0179
public import OAI.Computability.BorderVNP.PlaneProof.S0154
public import OAI.Computability.BorderVNP.PlaneProof.S0082
public import OAI.Computability.BorderVNP.PlaneProof.S0011
public import Mathlib.Tactic.FinCases
public import OAI.Computability.QuantumFactoring.BitStackTabulate
public import OAI.Computability.BorderVNP.PlaneProof.S0173
public import OAI.Computability.BorderVNP.PlaneProof.S0181

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellPacketCopy

/-! # Native copies of bit slices into the private-call packet

The opaque-field mode writes a zero tag before every bit. The external-input mode
writes the bits themselves. The enclosing encoder appends the opaque-field terminator
using the same destination cursor. Source and output may occur in either address order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketCopy

open VPVNP.BurstRAM CellPacketEncode

/-- Load and advance the input cursor, then write one raw or zero-prefixed bit. -/
def step (framed : Bool) : Code :=
  .seq (.block [.load 16 14, .binary .add 14 14 1]) (emit framed 16)

/-- Scan the half-open interval in registers 14 and 15. -/
def copy (framed : Bool) : Code := .whileLt 14 15 (step framed)

/-- End marker for an opaque field, emitted at the same cursor as its data. -/
def appendOne : Code := emit false 1

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Append the one-bit terminator in two ordinary instructions. -/
theorem appendOne_run (s : Bank w) (m : Memory w) (c : Constants (readings s))
    (fit : readings s 20 + 1 < 2^w) :
    BoundedRun pub macros appendOne s m 2 (Written (.ofWords s m) [true]) := by
  have safe : appendOne.fixedSafe w (readings pub) (.ofWords s m) := by
    simpa [appendOne, emit, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, addressOpFits,
      NatState.ofWords, c.2.1] using fit
  apply (appendOne.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨fun j hj => ?_, ?_, ?_⟩ <;>
    simp_all [appendOne, emit, Code.fixedEval, Code.evalNat, addressOp, NatState.ofWords, putDigits, c.2.1]

private theorem step_run (e : Bool) (s : Bank w) (m : Memory w) (b : Bool)
    (c : Constants (readings s)) (value : readings m (readings s 14) = b.toNat)
    (srcFit : readings s 14 + 1 < 2^w) (dstFit : readings s 20 + (tags e [b]).length < 2^w) :
    BoundedRun pub macros (step e) s m 6 (fun z => Fixed (readings s) z.reg ∧
      z.reg 14 = readings s 14 + 1 ∧ z.reg 20 = readings s 20 + (tags e [b]).length ∧
      z.mem = putDigits (readings m) (readings s 20) (tags e [b])) := by
  let fetch := Code.block [.load 16 14, .binary .add 14 14 1]
  have safe : fetch.fixedSafe w (readings pub) (.ofWords s m) := by
    simpa (config := {decide := true}) [fetch, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, NatState.ofWords, c.2.1] using srcFit
  apply (fetch.runFixed pub macros s m safe).seq (t := 4)
  intro t mt he
  have ht := congrArg NatState.reg he
  have hmem := congrArg NatState.mem he
  change readings mt = readings m at hmem
  have regs (j : Reg) (ha : j ≠ 14) (hb : j ≠ 16) : readings t j = readings s j := by
    simpa [fetch, Code.block, Code.fixedEval, Code.evalNat, ha, hb, NatState.ofWords] using congrFun ht j
  have hs : readings t 14 = readings s 14 + 1 := by
    simpa (config := {decide := true}) [fetch, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, NatState.ofWords, c.2.1] using congrFun ht 14
  have hb : readings t 16 = b.toNat := by
    simpa (config := {decide := true}) [fetch, Code.block, Code.fixedEval, Code.evalNat,
      NatState.ofWords, value] using congrFun ht 16
  have hd := regs 20 (by decide) (by decide)
  have hfixed : Fixed (readings s) (readings t) := fun j a b _ _ => regs j a b
  apply (emit_run (pub := pub) (macros := macros) e t mt 16 (by decide) b hb
    (hfixed.constants c) (by rwa [hd])).mono le_rfl
  intro z hz
  exact ⟨fun j a b _ d => (hz.regs j d).trans (regs j a b),
    (hz.regs 14 (by decide)).trans hs, hz.cursor.trans (congrArg (· + _) hd),
    hz.mem.trans (by change putDigits (readings mt) (readings t 20) _ = _; rw [hd,hmem])⟩

/-- The actual copy fills its entire output interval with the requested digits, advances both
cursors to their exclusive ends, and preserves the protected register bank. -/
theorem copy_run (e : Bool) (s : Bank w) (m : Memory w) (xs : List Bool)
    (c : Constants (readings s)) (stop : readings s 15 = readings s 14 + xs.length)
    (source : ∀ i : Fin xs.length, readings m (readings s 14 + i.val) = xs[i].toNat)
    (apart : readings s 14 + xs.length ≤ readings s 20 ∨ readings s 20 + (tags e xs).length ≤ readings s 14)
    (fit : readings s 20 + (tags e xs).length < 2^w) :
    BoundedRun pub macros (copy e) s m (7*xs.length+1) (fun z => Fixed (readings s) z.reg ∧
      z.reg 14 = readings s 15 ∧ z.reg 20 = readings s 20 + (tags e xs).length ∧
      z.mem = putDigits (readings m) (readings s 20) (tags e xs)) := by
  induction xs generalizing s m with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at stop
    refine ⟨_,s,m,.whileDone (show ¬ (s 14).val < (s 15).val from not_lt_of_ge stop.le),le_rfl,
      fun _ _ _ _ _ => rfl, stop.symm, ?_, ?_⟩ <;> simp [NatState.ofWords, putDigits]
  | cons b xs ih =>
    have splitTags : tags e (b::xs) = tags e [b] ++ tags e xs := tags_append e [b] xs
    simp only [splitTags, List.length_append] at fit apart ⊢
    simp only [List.length_cons] at stop apart
    have srcBound : readings s 15 < 2^w := (s 15).isLt
    have head : readings m (readings s 14) = b.toNat := by simpa using source ⟨0,by simp⟩
    obtain ⟨es,t,mt,first,hcost,fixed,hs,hd,hm⟩ :=
      step_run (pub := pub) (macros := macros) e s m b c head (by omega) (by omega)
    change readings t 14 = readings s 14 + 1 at hs
    change readings t 20 = readings s 20 + (tags e [b]).length at hd
    change readings mt = putDigits (readings m) (readings s 20) (tags e [b]) at hm
    have he : readings t 15 = readings s 15 := fixed 15 (by decide) (by decide) (by decide) (by decide)
    have tail (i : Fin xs.length) : readings mt (readings t 14 + i.val) = xs[i].toNat := by
      have hi := i.isLt
      rw [hm, putDigits_outside _ _ _ _ (by rcases apart with h|h <;> omega), hs,
        Nat.add_assoc, Nat.add_comm 1 i.val]
      exact source i.succ
    obtain ⟨fs,z,mz,last,hcost',fixed',hs',hd',hm'⟩ := ih t mt (fixed.constants c)
      (by omega) tail (by rcases apart with h|h <;> omega) (by omega)
    refine ⟨_,z,mz,.whileStep (show (s 14).val < (s 15).val from (show readings s 14 < readings s 15 by omega))
      first last, ?_, fixed.trans fixed', hs'.trans he, ?_, ?_⟩
    · change 1 + traceCost (es ++ fs) ≤ 7*(xs.length+1)+1
      rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
      omega
    · change readings z 20 = readings t 20 + (tags e xs).length at hd'
      change readings z 20 = _
      omega
    · rw [putDigits_append, ← hd, ← hm]; exact hm'

/-- The natural-state postcondition is also an exact equality of physical word memories. -/
theorem putWords_of_putDigits {m m' : Memory w} (dst : ℕ) (bs : List Bool) (positive : 1 < 2^w)
    (h : readings m' = putDigits (readings m) dst bs) :
    m' = Packing.Directory.ISA.putWords m dst (bs.map fun b => DiagonalResidueRAM.word w b.toNat) := by
  suffices aux : ∀ (m : Memory w) (dst : ℕ),
      readings (Packing.Directory.ISA.putWords m dst (bs.map fun b => DiagonalResidueRAM.word w b.toNat)) =
      putDigits (readings m) dst bs by
    funext j; exact Fin.ext (congrFun (h.trans (aux m dst).symm) j)
  clear h m m' dst
  induction bs with
  | nil => exact fun _ _ => rfl
  | cons b bs ih =>
    intro m dst
    simp only [List.map_cons, Packing.Directory.ISA.putWords, putDigits, ih]
    congr 1
    funext j
    by_cases hj : j = dst
    · subst j; simp only [readings, Function.update_self]
      exact DiagonalResidueRAM.word_val _ _ (by cases b <;> simp_all)
    · simp [readings, hj]

end RoutingISA.CellPacketCopy

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketBinaryCount

/-! # Reading a binary list length into a private unary counter

The input digits are most significant first. Each digit doubles the current
unary count with one scratch stack, then adds its low bit. The source, output
and the two other lexical counters stay available to the enclosing reader.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram

private def twice (k : Fin 3) : Program Register :=
  .seq (.push (.counter k) true) (.push (.counter k) true)

private def doubleBack (k : Fin 3) : Program Register :=
  .loop .scratch (twice k) (twice k)

private def digitStep (k : Fin 3) (b : Bool) : Program Register :=
  .seq (reverseMove (.counter k) .scratch)
    (.seq (doubleBack k) (if b then .push (.counter k) true else .skip))

/-- Consume the most-significant-first digit stack and build a unary count in slot `k`. -/
def countCode (k : Fin 3) : Program Register := .loop .digits (digitStep k false) (digitStep k true)

private def work (base : Store Register) (k : Fin 3) (bits : List Bool) (n t : ℕ) : Store Register
  | .digits => bits
  | .scratch => List.replicate t true
  | .counter i => if i = k then List.replicate n true else base (.counter i)
  | r => base r

private theorem write_count (base : Store Register) (k : Fin 3) (bits : List Bool) (n t m : ℕ) :
    Function.update (work base k bits n t) (.counter k) (List.replicate m true) = work base k bits m t := by
  funext r
  cases r <;> simp [Function.update,work]
  rename_i i
  split <;> simp_all

private theorem write_scratch (base : Store Register) (k : Fin 3) (bits : List Bool) (n t m : ℕ) :
    Function.update (work base k bits n t) .scratch (List.replicate m true) = work base k bits n m := by
  funext r; cases r <;> simp [work, Function.update]

private theorem write_digits (base : Store Register) (k : Fin 3) (a b : List Bool) (n t : ℕ) :
    Function.update (work base k a n t) .digits b = work base k b n t := by
  funext r; cases r <;> simp [work, Function.update]

private theorem push_one (base : Store Register) (k : Fin 3) (bits : List Bool) (n t : ℕ) :
    Runs (.push (.counter k) true) (work base k bits n t) (work base k bits (n+1) t) 1 := by
  have a := Runs.push (work base k bits n t) (.counter k) true
  have h : true :: work base k bits n t (.counter k) = List.replicate (n+1) true := by
    simp [work,List.replicate_succ]
  rw [h, write_count] at a
  exact a

private theorem doubleBack_runs (base : Store Register) (k : Fin 3) (bits : List Bool) (n t : ℕ) :
    Runs (doubleBack k) (work base k bits n t) (work base k bits (n+2*t) 0) (3*t+1) := by
  induction t generalizing n with
  | zero =>
    simpa only [doubleBack,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using
      (Runs.loop_nil (k := Register.scratch) (p := twice k) (q := twice k) (s := work base k bits n 0) rfl)
  | succ t ih =>
    have h := (push_one base k bits n t).seq (push_one base k bits (n+1) t)
    have step : Runs (twice k)
        (Function.update (work base k bits n (t+1)) .scratch (List.replicate t true))
        (work base k bits (n+2) t) 2 := by rw [write_scratch]; exact h
    have loop := Runs.loop_true (p := twice k) (q := twice k)
      (show work base k bits n (t+1) .scratch = true :: List.replicate t true by simp [work,List.replicate_succ])
      step (ih (n+2))
    rw [show n+2*(t+1) = n+2+2*t by omega, show 3*(t+1)+1 = (3*t+1)+2+1 by omega]
    exact loop

private theorem digitStep_runs (base : Store Register) (k : Fin 3) (bits : List Bool) (n : ℕ) (b : Bool) :
    Runs (digitStep k b) (work base k bits n 0) (work base k bits (Nat.bit b n) 0) (5*n+3) := by
  have move := reverseMove_runs (Register.counter k) .scratch (by intro h; cases h) (work base k bits n 0)
  have src : work base k bits n 0 (.counter k) = List.replicate n true := by simp [work]
  rw [src, List.reverse_replicate, show work base k bits n 0 .scratch = [] from rfl, List.append_nil,
    show ([] : List Bool) = List.replicate 0 true from rfl, write_count, write_scratch, List.length_replicate] at move
  have back := doubleBack_runs base k bits 0 n
  rw [Nat.zero_add] at back
  cases b with
  | false =>
    have done := move.seq (back.seq (Runs.skip (work base k bits (2*n) 0)))
    rw [show 5*n+3 = (1+(3*n+1))+(2*n+1) by omega]
    exact done
  | true =>
    have done := move.seq (back.seq (push_one base k bits (2*n) 0))
    rw [show 5*n+3 = (1+(3*n+1))+(2*n+1) by omega]
    exact done

private def value (n : ℕ) (bits : List Bool) : ℕ := bits.foldl (fun a b => Nat.bit b a) n

private theorem value_ge (n : ℕ) (bits : List Bool) : n ≤ value n bits := by
  induction bits generalizing n with
  | nil => exact le_rfl
  | cons b bs ih =>
    exact (show n ≤ Nat.bit b n by cases b <;> simp [Nat.bit] <;> omega).trans (ih _)

private theorem count_runs (base : Store Register) (k : Fin 3) (bits : List Bool) (n : ℕ) :
    ∃ c ≤ (5*value n bits+4)*bits.length+1,
      Runs (countCode k) (work base k bits n 0) (work base k [] (value n bits) 0) c := by
  induction bits generalizing n with
  | nil => exact ⟨1,by simp,Runs.loop_nil rfl⟩
  | cons b bs ih =>
    let v := value (Nat.bit b n) bs
    obtain ⟨c,hc,tail⟩ := ih (Nat.bit b n)
    have step := digitStep_runs base k bs n b
    rw [← write_digits base k (b::bs) bs n 0] at step
    have hn := value_ge n (b::bs)
    change n ≤ v at hn
    refine ⟨c+(5*n+3)+1,?_,?_⟩
    · change c+(5*n+3)+1 ≤ (5*v+4)*(bs.length+1)+1
      change c ≤ (5*v+4)*bs.length+1 at hc
      rw [Nat.mul_add,Nat.mul_one]
      omega
    · cases b
      · exact Runs.loop_false rfl step tail
      · exact Runs.loop_true rfl step tail

private theorem value_bits (n : ℕ) : value 0 n.bits.reverse = n ∧ n.bits.length ≤ n := by
  induction n using Nat.binaryRec' with
  | zero => exact ⟨rfl,le_rfl⟩
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn]
    simp only [value,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_cons]
    constructor
    · exact congrArg (Nat.bit b) ih.1
    · cases b <;> simp [Nat.bit] at hn ⊢ <;> omega

/-- The decoder runs on the actual bank and returns exactly one unary token
per list element, within the clock expected by the nested packet reader. -/
theorem countCode_runs (k : Fin 3) (n : ℕ) (src out : List Bool) (ct : Fin 3 → List Bool) (hc : ct k = []) :
    ∃ c ≤ 20*(n+1)^2, Runs (countCode k) (Function.update (bank src out ct) .digits n.bits.reverse)
      (bank src out (Function.update ct k (List.replicate n true))) c := by
  obtain ⟨a,ha,run⟩ := count_runs (bank src out ct) k n.bits.reverse 0
  obtain ⟨hv,hl⟩ := value_bits n
  rw [hv, List.length_reverse] at ha
  rw [hv] at run
  have initial : Function.update (bank src out ct) .digits n.bits.reverse =
      work (bank src out ct) k n.bits.reverse 0 0 := by
    funext r; cases r <;> simp [work, bank, Function.update]
    rintro rfl
    exact hc
  have final : work (bank src out ct) k [] n 0 = bank src out (Function.update ct k (List.replicate n true)) := by
    funext r; cases r <;> simp [work, bank, Function.update]
  refine ⟨a,?_,initial.symm ▸ final ▸ run⟩
  exact ha.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left (5*n+4) hl) 1).trans (by nlinarith))

/-- The decoder supplies the count header for any of the three nesting levels. -/
def binaryCountRoutine (k : Fin 3) : CountRoutine k := ⟨countCode k,20,countCode_runs k⟩

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAExternalSeedModel

/-!
# Seeding the sparse cell descriptor from live boundary words

Registers three, four, and five name the source base, bit count, and destination base.
The source index decreases as the output address advances. The ordinary contiguous
store routine uses register twenty as its cursor, so the program saves and restores
the caller's value of that register.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ExternalSeed

open VPVNP.BurstRAM Packing.Directory.ISA CompactMachine DiagonalResidueRAM

/-- Save the caller's cursor and initialize the bounded scan. -/
def setup : Code := .block [.copy 7 20, .constant 0 0, .constant 1 1, .copy 6 0, .copy 20 5]

/-- Read the next source in reverse address order, check its binary value, and advance the count. -/
def read : Code := .block [.binary .sub 8 4 6, .binary .sub 8 8 1, .binary .add 8 3 8,
  .load 9 8, .ifEq 9 0 .nop (requireEq 9 1), .binary .add 6 6 1]

/-- Source registers of the fixed twelve sparse record digits. -/
def recordRegs : List Reg := [1,0,0,0,0,0,0,0,0,0,9,1]

/-- One checked boundary read followed by its twelve actual RAM writes. -/
def step : Code := .seq read (pushWords recordRegs)

/-- Native seed prefix, ending at the caller's original register twenty. -/
def writer : Code := .seq setup (.seq (.whileLt 6 4 step) (.copy 20 7))

/-- Boundary record prefix after processing the first `i` chronological inputs. -/
def recordPrefix (w : ℕ) (xs : List Bool) (i : ℕ) : List (Word w) :=
  ((xs.reverse.take i).flatMap literalRecord).map (fun b => word w b.toNat)

/-- Each processed bit occupies exactly twelve consecutive word addresses. -/
theorem length_prefix {w : ℕ} (xs : List Bool) {i : ℕ} (hi : i ≤ xs.length) :
    (recordPrefix w xs i).length = 12*i := by
  let ys := xs.reverse.take i
  have h := length_externalRecords ys.reverse
  simpa [recordPrefix, externalRecords, ys, Nat.min_eq_left hi] using h

/-- Advancing the scan appends precisely one literal record for the reverse-addressed bit. -/
theorem prefix_succ {w : ℕ} (xs : List Bool) {i : ℕ} (hi : i < xs.length) :
    recordPrefix w xs (i+1) = recordPrefix w xs i ++
      (literalRecord xs[xs.length-i-1]).map (fun b => word w b.toNat) := by
  have hr : i < xs.reverse.length := by simpa using hi
  simp only [recordPrefix, ← List.take_concat_get' xs.reverse i hr, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.getElem_reverse]
  simp only [show xs.length-1-i = xs.length-i-1 by omega]

/-- The register value assigned to each emitted bit equals the prescribed literal record word. -/
theorem recordRegs_map {w : ℕ} (s : Bank w) (b : Bool) (hz : s 0 = word w 0)
    (ho : s 1 = word w 1) (hb : s 9 = word w b.toNat) :
    recordRegs.map s = (literalRecord b).map (fun v => word w v.toNat) := by
  simp [recordRegs, literalRecord, hz, ho, hb]

end RoutingISA.ExternalSeed

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellEmitAddress

/-! # Printing native arithmetic-address layouts on private stacks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open CellMacro.Generator (exprBits)
open RationalHitting.StackLanguage (codeWord)

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
variable {f : β → α} {a b : α → NatExpr} {n : α → ℕ}

/-- Change the source of an address computation by an actual preprocessing procedure. -/
noncomputable def preAddr (p : Address ea a) (q : Procedure eb ea f) :
    Address eb (fun x => a (f x)) := fun d => (p d).comp q

/-- Print a fixed lexical index or other constant address template. -/
noncomputable def constAddr (ea : α → List Bool) (a : NatExpr) : Address ea (fun _ => a) :=
  fun d => constWord (exprBits d a)

private noncomputable def litHead (p : Procedure ea Nat.bits n) : Word ea (fun x => exprBits 0 (.lit (n x))) :=
  let raw : Word ea (fun x => (n x).bits) := p.result (fun _ => rfl)
  (wordPrepend (codeWord [false] ++ codeWord [false] ++ codeWord [false]) (framed raw)).congrFun (by
    intro x
    change _ = codeWord [false] ++ (codeWord [false] ++ (codeWord [false] ++ (codeWord (n x).bits ++ [])))
    simp [List.append_assoc])

/-- The private source field supplies the binary literal at every chosen output depth. -/
noncomputable def litAddr (p : Procedure ea Nat.bits n) : Address ea (fun x => .lit (n x))
  | 0 => litHead p
  | d+1 => (wordAppend (framed (litHead p))
      (constWord (codeWord (exprBits d (.lit 0)) ++ exprBits d (.lit 0)))).congrFun (fun _ => rfl)

private noncomputable def binAddr (op : NatExpr → NatExpr → NatExpr)
    (h0 : ∀ u v, exprBits 0 (op u v) = exprBits 0 (op (.lit 0) (.lit 0)))
    (hs : ∀ d u v, exprBits (d+1) (op u v) =
      codeWord (exprBits 0 (op (.lit 0) (.lit 0))) ++ (codeWord (exprBits d u) ++ exprBits d v))
    (p : Address ea a) (q : Address ea b) : Address ea (fun x => op (a x) (b x))
  | 0 => (constWord _).congrFun (fun _ => (h0 ..).symm)
  | d+1 => (wordPrepend (codeWord (exprBits 0 (op (.lit 0) (.lit 0))))
      (wordAppend (framed (p d)) (q d))).congrFun (fun _ => (hs ..).symm)

/-- Native expression serialization for a sum of two dynamic addresses. -/
noncomputable def addAddr (p : Address ea a) (q : Address ea b) : Address ea (fun x => .add (a x) (b x)) :=
  binAddr NatExpr.add (fun _ _ => rfl) (fun _ _ _ => rfl) p q

/-- Native expression serialization for a product of two dynamic addresses. -/
noncomputable def mulAddr (p : Address ea a) (q : Address ea b) : Address ea (fun x => .mul (a x) (b x)) :=
  binAddr NatExpr.mul (fun _ _ => rfl) (fun _ _ _ => rfl) p q

/-- Native expression serialization for truncated subtraction. -/
noncomputable def subAddr (p : Address ea a) (q : Address ea b) : Address ea (fun x => .sub (a x) (b x)) :=
  binAddr NatExpr.sub (fun _ _ => rfl) (fun _ _ _ => rfl) p q

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellProfileTermFold

/-! # The two passes emitting a right fold of Boolean cell terms

Each operand is written at its actual temporary-stack offset in the forward pass.
The terminal literal and one fixed NAND fragment per operand finish the fold.
The identity applies to the framed stream consumed by the private generator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.TermFold

open CellMacro CellMacro.Generator

/-- The Boolean operator used by a right fold. -/
def join (disj : Bool) : Term → Term → Term := if disj then .or else .and

/-- Bytes following each left operand in the forward pass. -/
def between (depth : ℕ) (disj : Bool) : List Bool :=
  if disj then serialized depth flip else []

/-- Bytes returning from a right operand to its caller. -/
def finish (depth : ℕ) (disj : Bool) : List Bool :=
  if disj then serialized depth flip ++ serialized depth (.fixed .nand)
  else serialized depth (.fixed .nand) ++ serialized depth flip

private theorem emit_join (depth tmp : ℕ) (disj : Bool) (a b : Term) :
    serialized depth ((join disj a b).emit tmp) =
      (serialized depth (a.emit tmp) ++ between depth disj) ++
        serialized depth (b.emit (tmp+1)) ++ finish depth disj := by
  cases disj <;>
    simp only [join, between, finish, Bool.false_eq_true, ↓reduceIte, Term.emit,
      sequence, List.foldr_cons, List.foldr_nil, serialized, wire, records_append,
      records, List.append_nil, List.append_assoc]

private theorem emit_range' (depth tmp start count : ℕ) (disj terminal : Bool) (f : ℕ → Term) :
    serialized depth ((((List.range' start count).map f).foldr (join disj)
      (.lit terminal)).emit (tmp+start)) =
    (List.range' start count).flatMap (fun i =>
      serialized depth ((f i).emit (tmp+i)) ++ between depth disj) ++
    serialized depth (.fixed (.literal terminal)) ++
    (List.range count).flatMap (fun _ => finish depth disj) := by
  induction count generalizing start with
  | zero => simp [Term.emit]
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.foldr_cons, emit_join]
    rw [Nat.add_assoc, ih, List.flatMap_cons, List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-- Exact serialization as two flat maps; the depth of the fold does not duplicate
any previously emitted partial word. -/
theorem emit_range (depth tmp count : ℕ) (disj terminal : Bool) (f : ℕ → Term) :
    serialized depth ((((List.range count).map f).foldr (join disj)
      (.lit terminal)).emit tmp) =
    (List.range count).flatMap (fun i =>
      serialized depth ((f i).emit (tmp+i)) ++ between depth disj) ++
    serialized depth (.fixed (.literal terminal)) ++
    (List.range count).flatMap (fun _ => finish depth disj) := by
  simpa only [← List.range_eq_range',Nat.add_zero] using emit_range' depth tmp 0 count disj terminal f

private theorem wordIs_range' (start count j : ℕ) (a : ℕ → NatExpr) :
    wordIs ((List.range' start count).map a) (j >>> start) =
    ((List.range' start count).map (fun i => (Term.wire (a i)).equal (.lit (j.testBit i)))).foldr
      Term.and (.lit (decide (j >>> (start+count) = 0))) := by
  induction count generalizing start with
  | zero => simp [wordIs]
  | succ n ih =>
    simp only [List.range'_succ, List.map_cons, List.foldr_cons, wordIs]
    have hd : (j >>> start)/2 = j >>> (start+1) := by
      rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (j >>> start)]
    rw [← Nat.testBit_zero, Nat.testBit_shiftRight, Nat.add_zero, hd, ih]
    rw [show start+1+n = start+(n+1) by omega]

/-- Word equality is the right fold of the actual digit tests. Its terminal bit
rejects any remaining high digits, including when the declared width is zero. -/
theorem wordIs_range (count j : ℕ) (a : ℕ → NatExpr) :
    wordIs ((List.range count).map a) j =
    ((List.range count).map (fun i => (Term.wire (a i)).equal (.lit (j.testBit i)))).foldr
      Term.and (.lit (decide (j.size ≤ count))) := by
  have hz : j >>> count = 0 ↔ j.size ≤ count := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (by positivity), Nat.size_le]
  simpa only [← List.range_eq_range', Nat.shiftRight_zero, Nat.zero_add,hz] using
    wordIs_range' 0 count j a

end CellSparse.Packet.TermFold

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellEmitLists

/-! # Concatenating static record bodies into a compact command sequence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator

/-- Serialized sequences concatenate their component streams, including the empty sequence. -/
theorem serialized_sequence_list (d : ℕ) (l : List Stmt) :
    serialized d (sequence l) = l.flatMap (serialized d) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simpa only [List.flatMap_cons,sequence,List.foldr_cons,serialized,wire,records_append] using
      congrArg (serialized d x ++ ·) ih

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool}

/-- Visit each metadata record and emit the corresponding stored command tree. -/
noncomputable def sequenceMap (b : β) {l : α → List β} {f : α → β → Stmt}
    (hl : Procedure ea (listCode eb) l) (hf : Statement (prodCode ea eb) (fun z => f z.1 z.2)) :
    Statement ea (fun x => sequence ((l x).map (f x))) :=
  (flatMapList (f := fun a i => serialized 8 (f a i)) b hl hf).congrFun (fun x => by rw [serialized_sequence_list,List.flatMap_def,List.flatMap_def,List.map_map]; rfl)

/-- Emit a command body for each explicitly stored row together with its zero-based index. -/
noncomputable def sequenceMapIdx (b : β) {l : α → List β} {f : α → ℕ → β → Stmt}
    (hl : Procedure ea (listCode eb) l)
    (hf : Statement (prodCode ea (prodCode Nat.bits eb)) (fun z => f z.1 z.2.1 z.2.2)) :
    Statement ea (fun x => sequence ((l x).zipIdx.map fun z => f x z.2 z.1)) :=
  (flatMapIdxList (f := fun a i b => serialized 8 (f a i b)) b hl hf).congrFun (fun x => by
    rw [serialized_sequence_list,List.mapIdx_eq_zipIdx_map,List.flatMap_def,List.map_map]
    rfl)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketReadTags

/-! # Literal binary constructor-tag dispatch for the sparse packet reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram

private theorem headF (p q : Program Register) {src out : List Bool} {ct : Fin 3 → List Bool}
    {s : Store Register} {c : ℕ} (r : Runs p (bank src out ct) s c) :
    Runs (.cases .input .skip p q) (bank (false :: src) out ct) s (c+1) := by
  apply Runs.cases_false (k := Register.input) (s := bank (false::src) out ct) (xs := src) rfl
  have he : Function.update (bank (false::src) out ct) .input src = bank src out ct := by
    funext k; cases k <;> rfl
  exact he.symm ▸ r

private theorem headT (p q : Program Register) {src out : List Bool} {ct : Fin 3 → List Bool}
    {s : Store Register} {c : ℕ} (r : Runs q (bank src out ct) s c) :
    Runs (.cases .input .skip p q) (bank (true :: src) out ct) s (c+1) := by
  apply Runs.cases_true (k := Register.input) (s := bank (true::src) out ct) (xs := src) rfl
  have he : Function.update (bank (true::src) out ct) .input src = bank src out ct := by
    funext k; cases k <;> rfl
  exact he.symm ▸ r

/-- Literal trie for the marker, little-endian bits, and terminating marker of tags zero to three. -/
def tagDispatch (p : Fin 4 → Program Register) : Program Register :=
  let node (f t : Program Register) := Program.cases Register.input .skip f t
  let tt (r : Program Register) := node .skip (node .skip r)
  node .skip (node (node (node (tt (p 2)) .skip) (node (tt (p 3)) (p 1))) (p 0))

/-- Every tag consumes its entire serialized numeral and executes exactly its selected branch. -/
theorem tagDispatch_run (p : Fin 4 → Program Register) (i : Fin 4) (src out : List Bool)
    (ct : Fin 3 → List Bool) (s : Store Register) (c : ℕ) (r : Runs (p i) (bank src out ct) s c) :
    Runs (tagDispatch p) (bank (wire [i.val] ++ src) out ct) s (c+(wire [i.val]).length) := by
  fin_cases i
  · exact headT _ _ (headT _ _ r)
  · exact headT _ _ (headF _ _ (headT _ _ (headT _ _ r)))
  · exact headT _ _ (headF _ _ (headF _ _ (headF _ _ (headT _ _ (headT _ _ r)))))
  · exact headT _ _ (headF _ _ (headT _ _ (headF _ _ (headT _ _ (headT _ _ r)))))

private theorem tag_cost (k : Fin 4) (n C c : ℕ) (hc : c ≤ C*(n+1)^2) :
    c+(wire [k.val]).length ≤ (C+1)*((wire [k.val]).length+n+1)^2 := by
  let t := (wire [k.val]).length
  have h₁ := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (show n+1 ≤ t+n+1 by omega) 2)
  have h₂ : t ≤ (t+n+1)^2 := by nlinarith only [Nat.zero_le ((t+n)^2),Nat.zero_le t,Nat.zero_le n]
  change c+t ≤ (C+1)*(t+n+1)^2
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Weaken a typed reader's clean-counter precondition for composition with other constructors. -/
def typedReserve {α : Type} {raw : α → List ℕ} {enc : α → List Bool} {K L : Finset (Fin 3)}
    (p : TypedReader raw enc K) (hk : K ⊆ L) : TypedReader raw enc L :=
  fun emit => (p emit).reserve hk

/-- Tagged sum of four literal packet payloads in the public constructor order. -/
def tagFields {α β γ δ : Type} (f : α → List ℕ) (g : β → List ℕ) (h : γ → List ℕ)
    (j : δ → List ℕ) : α ⊕ β ⊕ γ ⊕ δ → List ℕ :=
  Sum.elim (fun a => 0 :: f a) (Sum.elim (fun b => 1 :: g b) (Sum.elim (fun c => 2 :: h c) (fun d => 3 :: j d)))

private def withPrefix {α : Type} {raw : α → List ℕ} {enc : α → List Bool} {K : Finset (Fin 3)}
    (p : TypedReader raw enc K) (bs : List Bool) (emit : Emit) :
    Reader (fun x => wire (raw x)) (fun x => (bs ++ enc x).flatMap emit) K := by
  let lit : Reader (fun _ : α => []) (fun _ => bs.flatMap emit) K :=
    (Reader.literal _).reserve (Finset.empty_subset K)
  let r := lit.followed (p emit)
  exact ((Finset.union_self K) ▸ r).castCode (fun _ => rfl) (fun _ => List.flatMap_append.symm)

/-- A fixed bit-stack switch decodes all four constructor tags and emits their exact nested
sum prefixes under the caller's quote depth. -/
def typedTagged4 {α β γ δ : Type} {K : Finset (Fin 3)}
    {fa : α → List ℕ} {fb : β → List ℕ} {fc : γ → List ℕ} {fd : δ → List ℕ}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool} {ed : δ → List Bool}
    (pa : TypedReader fa ea K) (pb : TypedReader fb eb K) (pc : TypedReader fc ec K) (pd : TypedReader fd ed K) :
    TypedReader (tagFields fa fb fc fd) (sumCode ea (sumCode eb (sumCode ec ed))) K := by
  intro emit
  let a := withPrefix pa [false] emit
  let b := withPrefix pb [true,false] emit
  let c := withPrefix pc [true,true,false] emit
  let d := withPrefix pd [true,true,true] emit
  let progs : Fin 4 → Program Register := ![a.program,b.program,c.program,d.program]
  let C := a.scale + b.scale + c.scale + d.scale
  refine ⟨tagDispatch progs,C+1,?_⟩
  intro x rest out ct hk
  have call {σ : Type} {raw : σ → List ℕ} {enc : σ → List Bool}
      (i : Fin 4) (p : Reader (fun x => wire (raw x)) enc K) (x : σ)
      (he : progs i = p.program) (hs : p.scale ≤ C) :
      ∃ u ≤ (C+1)*((wire (i.val::raw x)).length+1)^2,
        Runs (tagDispatch progs) (bank (wire (i.val::raw x) ++ rest) out ct)
          (bank rest ((enc x).reverse ++ out) ct) u := by
    obtain ⟨t,ht,hr⟩ := p.runs x rest out ct hk
    have hW : wire (i.val::raw x) = wire [i.val] ++ wire (raw x) := wire_append [i.val] _
    have hrun := tagDispatch_run progs i (wire (raw x) ++ rest) out ct _ t (he.symm ▸ hr)
    refine ⟨t+(wire [i.val]).length,?_,?_⟩
    · rw [hW,List.length_append]
      exact tag_cost i _ _ _ (ht.trans (Nat.mul_le_mul_right _ hs))
    · simpa only [hW,List.append_assoc] using hrun
  rcases x with x | (x | (x | x))
  · exact call 0 a x rfl (by dsimp only [C]; omega)
  · exact call 1 b x rfl (by dsimp only [C]; omega)
  · exact call 2 c x rfl (by dsimp only [C]; omega)
  · exact call 3 d x rfl (by dsimp only [C]; omega)

/-- Boolean table rows consume a literal zero or one numeral, and emit the actual Boolean bit. -/
def typedBoolean : TypedReader (fun b : Bool => [b.toNat]) Procedure.boolCode ∅ := by
  intro emit
  let f : Reader (fun _ : Unit => []) (fun _ => emit false) ∅ := Reader.literal _
  let t : Reader (fun _ : Unit => []) (fun _ => emit true) ∅ := Reader.literal _
  let ps : Fin 4 → Program Register := ![f.program,t.program,.skip,.skip]
  refine ⟨tagDispatch ps,f.scale+t.scale+7,?_⟩
  intro b rest out ct _
  cases b with
  | false =>
    obtain ⟨c,h,r⟩ := f.runs () rest out ct (by simp)
    have run := tagDispatch_run ps 0 rest out ct _ c r
    refine ⟨c+2,?_,?_⟩
    · change c ≤ f.scale*(0+1)^2 at h
      change c+2 ≤ (f.scale+t.scale+7)*(2+1)^2
      omega
    · simpa [Procedure.boolCode] using run
  | true =>
    obtain ⟨c,h,r⟩ := t.runs () rest out ct (by simp)
    have run := tagDispatch_run ps 1 rest out ct _ c r
    refine ⟨c+4,?_,?_⟩
    · change c ≤ t.scale*(0+1)^2 at h
      change c+4 ≤ (f.scale+t.scale+7)*(4+1)^2
      omega
    · simpa [Procedure.boolCode] using run

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellEmitWordCost

/-! # Input-specific physical clock for the private word emitters -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord)

variable {α : Type} {ea : α → List Bool} {a b : α → List Bool}

/-- The framing table uses seven source steps per payload bit and fixed overhead. -/
theorem meter_codeWordP (xs : List Bool) : codeWordP.meter xs ≤ 10*xs.length+7 := by
  have h := codeWordP.cost_le_bound xs
  change _ ≤ (Polynomial.C 7*Polynomial.X+Polynomial.C 5).eval xs.length at h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] at h
  simp only [Procedure.meter,id_eq,RationalHitting.StackLanguage.codeWord_length]
  omega

/-- The physical concatenation program has linear overhead in both of its child
executions and the words copied through its registers. -/
theorem meter_wordAppend (p : Word ea a) (q : Word ea b) (x : α) :
    (wordAppend p q).meter x ≤ 10^12*(p.meter x+q.meter x) := by
  have h := Procedure.meter_comp Procedure.append (p.pair q) x
  have hp := Procedure.meter_pair p q x
  have ha := Procedure.meter_append (a x,b x)
  have hw := p.words_le_meter x
  have hz := q.words_le_meter x
  simp only [id_eq] at hw hz
  simp only [prodCode,pairBits_length,id_eq] at ha
  unfold wordAppend
  omega

/-- Prepending a fixed prefix charges its actual length in addition to the
child's clean execution. -/
theorem meter_wordPrepend (tag : List Bool) (p : Word ea a) (x : α) :
    (wordPrepend tag p).meter x ≤ 32*(p.meter x+tag.length+1) := by
  let q := Procedure.prepend id tag
  have h := Procedure.meter_comp q p x
  have hp := q.cost_le_bound (a x)
  change q.cost (a x) ≤ (Polynomial.C (tag.length+1)).eval _ at hp
  rw [Polynomial.eval_C] at hp
  have hw := p.words_le_meter x
  simp only [id_eq] at hw
  have hq : q.meter (a x) ≤ 2*((a x).length+tag.length+1) := by
    simp only [Procedure.meter,id_eq,List.length_append]
    omega
  simpa only [wordPrepend,Procedure.meter_result] using (h.trans (by omega))

/-- A constant emitter clears its actual input and prints the fixed result. -/
theorem meter_constWord (ea : α → List Bool) (w : List Bool) (x : α) :
    (constWord (ea:=ea) w).meter x ≤ 3*((ea x).length+w.length+1) :=
  Procedure.meter_constant ea id w x

/-- Framing a computed payload is linear in its own measured execution. -/
theorem meter_framed (p : Word ea a) (x : α) : (framed p).meter x ≤ 120*p.meter x := by
  have h := Procedure.meter_comp codeWordP p x
  have hq := meter_codeWordP (a x)
  have hw := p.words_le_meter x
  simp only [id_eq] at hw
  exact h.trans (by omega)

/-- One complete native instruction record uses a marker and one framed payload. -/
theorem meter_singleRecord (p : Word ea a) (x : α) : (singleRecord p).meter x ≤ 4000*p.meter x := by
  have h := meter_wordPrepend [true] (framed p) x
  have hf := meter_framed p x
  have hw := p.words_le_meter x
  simp only [List.length_singleton] at h
  simpa only [singleRecord,Procedure.meter_congrFun] using h.trans (by omega)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellCQFTabStepCost

/-! # Cost of the concrete native tabulation body at one actual list prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → ℕ → β}

private theorem meter_listCons (e : β → List Bool) (b : β) (bs : List β) :
    (listCons e).meter (b,bs) ≤ 3*((prodCode e (listCode e) (b,bs)).length+1) := by
  have ht := (listCons e).cost_le_bound (b,bs)
  change _ ≤ (Polynomial.C (2:ℕ)).eval _ at ht
  rw [Polynomial.eval_C] at ht
  simp only [meter,prodCode,pairBits_length,listCode_length_cons]
  omega

private theorem meter_unarySuccessor (i : ℕ) : unarySuccessor.meter i ≤ 3*(i+1) := by
  have ht := unarySuccessor.cost_le_bound i
  change _ ≤ (1 : Polynomial ℕ).eval _ at ht
  rw [Polynomial.eval_one] at ht
  simp only [meter,unaryCode,List.length_replicate]; omega

/-- Only the actual user-supplied body is invoked. Its input is the original
environment and current unary index; prefix construction and projection cost
linearly in the sizes of that prefix, environment, and new row. -/
theorem meter_tabStepP (p : Procedure (prodCode unaryCode ea) eb (fun x => f x.2 x.1)) (i : ℕ) (a : α) (ys : List β) :
    (tabStepP p).meter (i,a,ys) ≤ 10^46*(p.meter (i,a) + (listCode eb ys).length + 1) := by
  let lc := listCode eb
  let ctx := prodCode ea lc
  let idx := first unaryCode ctx
  let rest := second unaryCode ctx
  let env := (first ea lc).comp rest
  let prev := (second ea lc).comp rest
  let inp := idx.pair env
  let child := p.comp inp
  let pairList := child.pair prev
  let cons := (listCons eb).comp pairList
  let inner := env.pair cons
  let succ := unarySuccessor.comp idx
  let z := (i,a,ys)
  have hidx := meter_first unaryCode ctx z
  have hrest := meter_second unaryCode ctx z
  have hen := meter_comp (first ea lc) rest z
  have hen' := meter_first ea lc (a,ys)
  have hprev := meter_comp (second ea lc) rest z
  have hprev' := meter_second ea lc (a,ys)
  have hi := meter_pair idx env z
  have hp := meter_comp p inp z
  have hpl := meter_pair child prev z
  have hl := meter_comp (listCons eb) pairList z
  have hl' := meter_listCons eb (f a i) ys
  have hinner := meter_pair env cons z
  have hsucc := meter_comp unarySuccessor idx z
  have hsucc' := meter_unarySuccessor i
  have htop := meter_pair succ inner z
  have hw := p.words_le_meter (i,a)
  change (succ.pair inner).meter z ≤ _
  change idx.meter z ≤ _ at hidx
  change rest.meter z ≤ _ at hrest
  change env.meter z ≤ 6*(rest.meter z+(first ea lc).meter (a,ys)) at hen
  change prev.meter z ≤ 6*(rest.meter z+(second ea lc).meter (a,ys)) at hprev
  change inp.meter z ≤ _ at hi
  change child.meter z ≤ 6*(inp.meter z+p.meter (i,a)) at hp
  change pairList.meter z ≤ _ at hpl
  change cons.meter z ≤ 6*(pairList.meter z+(listCons eb).meter (f a i,ys)) at hl
  change inner.meter z ≤ _ at hinner
  change succ.meter z ≤ 6*(idx.meter z+unarySuccessor.meter i) at hsucc
  simp only [z,ctx,lc,prodCode,pairBits_length,unaryCode,List.length_replicate] at *
  omega

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  meter_tabStepP)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellCQFMeasured

/-! # Uniform constants for actual cell-printer calls

The parameter `s` measures the particular input and intermediate words of a family of
calls. Keeping it fixed across a composition adds their costs without multiplying degrees.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {I A B C : Type} {ea : A → List Bool} {eb : B → List Bool} {ec : C → List Bool}
variable {f : A → B} {g : B → C}

/-- A single fixed coefficient bounds every actual call in this family. -/
def Measured (s : I → ℕ) (d : ℕ) (p : Procedure ea eb f) (arg : I → A) : Prop :=
  ∃ K : ℕ, ∀ x, p.meter (arg x) ≤ K*(s x+1)^d

/-- The output word grows by at most one bit per transition in the actual clean run. -/
theorem output_le_cost (p : Procedure ea eb f) (a : A) : (eb (f a)).length ≤ (ea a).length+p.cost a := by
  have h := (p.ticks_cost a).length_le p.output
  simp only [singletonStore,Function.update_self] at h
  by_cases he : p.output = p.input
  · simpa only [he,Function.update_self] using h
  · simp only [Function.update_of_ne he,List.length_nil,Nat.zero_add] at h
    omega

/-- Bound the full call charge, including input and output lengths, at the degree of the
concrete primitive applied to its actual input encoding. -/
theorem Measured.of_degree (s : I → ℕ) (d : ℕ) (hd : 0 < d) (p : Procedure ea eb f) (arg : I → A)
    (hg : p.bound.natDegree ≤ d) {H : ℕ} (hlen : ∀ x, (ea (arg x)).length+1 ≤ H*(s x+1)) :
    Measured s d p arg := by
  refine ⟨(2*p.bound.eval 1+2)*H^d,fun x => ?_⟩
  have h := p.cost_pow (arg x) hg
  have ho := output_le_cost p (arg x)
  let n := (ea (arg x)).length
  have hbase : n+1 ≤ (n+1)^d := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (Nat.zero_lt_succ n) (show 1 ≤ d from hd))
  have hsize := Nat.pow_le_pow_left (hlen x) d
  rw [Nat.mul_pow] at hsize
  have hscaled := Nat.mul_le_mul_left (2*p.bound.eval 1+2) hsize
  rw [Nat.add_mul,Nat.mul_assoc] at hscaled
  unfold meter
  dsimp only [n] at hbase
  rw [Nat.mul_assoc]
  have hh : 2*(p.bound.eval 1*((ea (arg x)).length+1)^d) + 2*((ea (arg x)).length+1)^d ≤
      (2*p.bound.eval 1+2)*(H^d*(s x+1)^d) := by
    simpa only [Nat.add_mul, Nat.mul_assoc] using hscaled
  omega

/-- Two installed calls with the same physical size parameter preserve their clock degree. -/
theorem Measured.comp {s : I → ℕ} {d : ℕ} (p : Procedure ea eb f) (q : Procedure eb ec g)
    (arg : I → A) (hp : Measured s d p arg) (hq : Measured s d q (fun x => f (arg x))) :
    Measured s d (q.comp p) arg := by
  obtain ⟨P,hp⟩ := hp
  obtain ⟨Q,hq⟩ := hq
  refine ⟨6*(P+Q),fun x => (meter_comp q p (arg x)).trans ?_⟩
  rw [Nat.mul_assoc,Nat.add_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (hp x) (hq x))

/-- Capturing two computed fields shares the clock degree of the two subcalls. -/
theorem Measured.pair {s : I → ℕ} {d : ℕ} {h : A → C} (p : Procedure ea eb f) (q : Procedure ea ec h)
    (arg : I → A) (hp : Measured s d p arg) (hq : Measured s d q arg) :
    Measured s d (p.pair q) arg := by
  obtain ⟨P,hp⟩ := hp
  obtain ⟨Q,hq⟩ := hq
  refine ⟨(2*10^9)*(P+Q),fun x => (meter_pair p q (arg x)).trans ?_⟩
  rw [Nat.mul_assoc (2*10^9) (P+Q),Nat.add_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (hp x) (hq x))

/-- Semantic rewriting of a fixed program is transparent to the measured charge. -/
@[simp] theorem Measured.congrFun {s : I → ℕ} {d : ℕ} {h : A → B}
    (p : Procedure ea eb f) (eqn : ∀ a, f a = h a) (arg : I → A) :
    Measured s d (p.congrFun eqn) arg ↔ Measured s d p arg := by
  simp only [Measured,meter_congrFun]

/-- Apply a measured routine to a family of actual arguments whose physical sizes
are bounded linearly by the caller's size parameter. -/
theorem Measured.reparam {J : Type} {s : I → ℕ} {t : J → ℕ} {d : ℕ}
    {p : Procedure ea eb f} {arg : I → A} (hp : Measured s d p arg) (u : J → I)
    {H : ℕ} (hu : ∀ j, s (u j)+1 ≤ H*(t j+1)) :
    Measured t d p (fun j => arg (u j)) := by
  obtain ⟨K,hK⟩ := hp
  refine ⟨K*H^d,fun j => (hK (u j)).trans ?_⟩
  have h := Nat.mul_le_mul_left K (Nat.pow_le_pow_left (hu j) d)
  simpa only [Nat.mul_pow,Nat.mul_assoc] using h

/-- A clock bound is monotone in its natural exponent. -/
theorem Measured.enlarge {s : I → ℕ} {d e : ℕ} {p : Procedure ea eb f} {arg : I → A}
    (hp : Measured s d p arg) (h : d ≤ e) : Measured s e p arg := by
  obtain ⟨K,hK⟩ := hp
  exact ⟨K,fun x => (hK x).trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_right (by omega) h))⟩

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  Measured
  output_le_cost
  Measured.of_degree
  Measured.comp
  Measured.pair
  Measured.congrFun
  Measured.reparam
  Measured.enlarge)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicPopulationBudget

/-! # Descriptor-linear population work in the paper's size parameters

The stable cover index grows exponentially with depth. Thus reading the
whole canonical quaternion key costs logarithmically many bits in the tile
count, even when the numerical key space contains many unused words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit
open scoped Classical

/-- The sort, segmented additions and row masking take at most cubic work per padded lane. -/
theorem laneCost_le (b k w : ℕ) : laneCost b k w ≤ 200*(b+k+w+1)^3 := by
  unfold laneCost
  ring_nf
  omega

/-- The standard width for an expanded-size bound accommodates every bin's
actual width, including a bin containing all active bits. -/
theorem count_fits_expanded {D S w : ℕ} {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    {A : Type} (bin : N.Edge → Option A) (total : (∑ e, N.width e) ≤ S)
    (words : Nat.clog 2 (S+1) ≤ w) (a : A) : SeedIntervals.count N bin a < 2^w := by
  rw [SeedIntervals.count_eq_sum]
  have hc : (∑ e, if bin e = some a then N.width e else 0) ≤ ∑ e, N.width e :=
    Finset.sum_le_sum fun _ _ => by split <;> omega
  exact (Nat.lt_succ_of_le (hc.trans total)).trans_le ((Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) words))

/-- Cover depth is bounded by the binary logarithm of the actual product tile count. -/
theorem depth_le_clog_tiles (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] (l : ℕ) :
    l ≤ Nat.clog 2 (Fintype.card (I → Deck l)) + 2 := by
  cases l with
  | zero => omega
  | succ l =>
    cases l with
    | zero => omega
    | succ l =>
      have hp : 2^l ≤ Fintype.card (Deck (l+2)) := by
        rw [← Nat.card_eq_fintype_card,deck_card,tileCount_eq]
        exact (Nat.pow_le_pow_left (by decide : 2 ≤ 7^3) _).trans
          (Nat.le_mul_of_pos_right _ tileCount_two_bounds.1)
      have hs : Fintype.card (Deck (l+2)) ≤ Fintype.card (I → Deck (l+2)) :=
        Fintype.card_le_of_injective (Function.const I) Function.const_injective
      have h := Nat.clog_mono_right 2 (hp.trans hs)
      rw [Nat.clog_pow _ _ (by decide)] at h
      exact Nat.add_le_add_right h 2

/-- For fixed motion costs, number of factors and relative bins, the exact batch cost is
linear in reserved descriptors plus tiles, times a polynomial in the logarithm of the
expanded bound and tile count. The expanded bound covers all rows and their word values. -/
theorem jointCost_polylog (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] (q bins C e : ℕ) :
    ∃ A p : ℕ, ∀ (d l w rows S : ℕ), d ≤ l → rows ≤ S → w ≤ Nat.clog 2 (S+1) →
      let V := Fintype.card (I → Deck l)
      let v := rows + V*bins
      let r := Nat.clog 2 bins
      1 + rows*(C*(d+1)^e) + (rows*r*(2*bins+1) + 2*(v+1)*laneCost (Nat.clog 2 v) (r+keyWidth q l) w) ≤
        (rows+V+1)*A*(Nat.clog 2 (S+V+2)+1)^p := by
  let r := Nat.clog 2 bins
  let K := Nat.clog 2 (bins+1) + r + 270*q + 4
  let A := 1 + C*3^e + r*(2*bins+1) + 400*(bins+1)*K^3
  refine ⟨A,max 3 e,?_⟩
  intro d l w rows S hd hrows hw V v
  let L := Nat.clog 2 (S+V+2)+1
  let N := rows+V+1
  have hL : 1 ≤ L := Nat.le_add_left _ _
  have depth := depth_le_clog_tiles I l
  have hvol := Nat.clog_mono_right 2 (show V ≤ S+V+2 by omega)
  have hdep : l+1 ≤ 3*L := by change l ≤ Nat.clog 2 V + 2 at depth; dsimp [L]; omega
  have hword : w ≤ L := by
    exact hw.trans ((Nat.clog_mono_right 2 (by omega : S+1 ≤ S+V+2)).trans (Nat.le_succ _))
  have count : v ≤ (bins+1)*(S+V+2) := by dsimp [v]; nlinarith only [hrows]
  have sort : Nat.clog 2 v ≤ Nat.clog 2 (bins+1) + Nat.clog 2 (S+V+2) := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact count.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))
  have hkey : keyWidth q l ≤ 270*q*L := by
    change q*(30*(l+1)*3) ≤ _
    calc
      _ = 90*q*(l+1) := by ring
      _ ≤ 90*q*(3*L) := Nat.mul_le_mul_left _ hdep
      _ = _ := by ring
  have words : Nat.clog 2 v+(r+keyWidth q l)+w+1 ≤ K*L := by
    have hs := Nat.le_mul_of_pos_right (Nat.clog 2 (bins+1)) hL
    have hr := Nat.le_mul_of_pos_right r hL
    have hx : Nat.clog 2 (S+V+2) ≤ L := Nat.le_succ _
    simp only [K,Nat.add_mul]
    omega
  have hc : laneCost (Nat.clog 2 v) (r+keyWidth q l) w ≤ 200*(K*L)^3 :=
    (laneCost_le ..).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left words _))
  have hpad : v+1 ≤ N*(bins+1) := by dsimp [N,v]; nlinarith
  have hrow : rows ≤ N := by dsimp [N]; omega
  have hn : 1 ≤ N := Nat.le_add_left _ _
  have hbase : d+1 ≤ 3*L := (Nat.add_le_add_right hd 1).trans hdep
  have hE : L^e ≤ L^(max 3 e) := Nat.pow_le_pow_right hL (le_max_right ..)
  have h3 : L^3 ≤ L^(max 3 e) := Nat.pow_le_pow_right hL (le_max_left ..)
  have h1 : 1 ≤ L^(max 3 e) := Nat.one_le_pow _ _ hL
  have hrun : rows*(C*(d+1)^e) ≤ N*(C*3^e)*L^(max 3 e) := by
    calc
      _ ≤ N*(C*(3*L)^e) := Nat.mul_le_mul hrow (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _))
      _ = N*(C*3^e)*L^e := by rw [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hE
  have htag : rows*r*(2*bins+1) ≤ N*(r*(2*bins+1))*L^(max 3 e) := by
    calc
      _ ≤ N*r*(2*bins+1) := by gcongr
      _ = N*(r*(2*bins+1))*1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  have hsort : 2*(v+1)*laneCost (Nat.clog 2 v) (r+keyWidth q l) w ≤
      N*(400*(bins+1)*K^3)*L^(max 3 e) := by
    calc
      _ ≤ 2*(N*(bins+1))*(200*(K*L)^3) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hpad) hc
      _ = N*(400*(bins+1)*K^3)*L^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h3
  have hone : 1 ≤ N*L^(max 3 e) := by simpa only [one_mul] using Nat.mul_le_mul hn h1
  change 1 + rows*(C*(d+1)^e) + (rows*r*(2*bins+1) + _) ≤ N*A*L^(max 3 e)
  calc
    _ ≤ N*L^(max 3 e) + N*(C*3^e)*L^(max 3 e) +
        (N*(r*(2*bins+1))*L^(max 3 e) + N*(400*(bins+1)*K^3)*L^(max 3 e)) :=
      Nat.add_le_add (Nat.add_le_add hone hrun) (Nat.add_le_add htag hsort)
    _ = N*A*L^(max 3 e) := by dsimp only [A]; ring

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end
