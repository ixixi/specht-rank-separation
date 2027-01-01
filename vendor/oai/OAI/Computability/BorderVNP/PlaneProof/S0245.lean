module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0149
public import OAI.Computability.BorderVNP.PlaneProof.S0084
public import OAI.Computability.BorderVNP.PlaneProof.S0238
public import OAI.Computability.VPVNP.LiveHeaderBits
public import OAI.Computability.BorderVNP.PlaneProof.S0239
public import OAI.Computability.BorderVNP.PlaneProof.S0112
public import OAI.Computability.BorderVNP.PlaneProof.S0122
public import OAI.Computability.BorderVNP.PlaneProof.S0070
public import OAI.Computability.BorderVNP.PlaneProof.S0177

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeISASelectorRead

/-! # Reading the little-endian selector of one physical cube packet

Register 24 contains the packet prefix base, 41 the number of bits, and 42 the
exclusive number of valid selector ranks. The decoded rank returns in 43.
The loop visits the input positions backwards, accumulating high bits first.
Any nonbinary memory word or spare rank takes an actual rejection instruction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SelectorRead

open RoutingISA VPVNP.BurstRAM VPVNP.RAMSerialization Finset

/-- Interpret a possibly malformed word array by testing each addressed word for one.
The native test checks binarity separately, so this defines a value on every input. -/
def decoded (mem : ℕ → ℕ) (base width : ℕ) : Word width :=
  (wordBits width).symm (fun j => decide (mem (base+j.val) = 1))

/-- All input words are bits and the ordinal they encode lies in the selector range. -/
def Valid (mem : ℕ → ℕ) (base width count : ℕ) : Prop :=
  (∀ j < width, mem (base+j) < 2) ∧ (decoded mem base width).val < count

private theorem digit (mem : ℕ → ℕ) (base width k : ℕ) (hk : k < width) :
    (if mem (base+k) = 1 then 1 else 0) = (decoded mem base width).val / 2^k % 2 := by
  let a := decoded mem base width
  have h : a.val.testBit k = decide (mem (base+k)=1) :=
    (VPVNP.LiveHeader.testBit_wordBits a ⟨k,hk⟩).trans (congrFun ((wordBits width).apply_symm_apply _) ⟨k,hk⟩)
  rw [Nat.testBit_eq_decide_div_mod_eq] at h
  have e : a.val/2^k%2 = 1 ↔ mem (base+k)=1 := by simpa only [decide_eq_decide] using h
  change _ = a.val/2^k%2
  split <;> omega

/-- The two increments are the cursor and the two-valued alphabet limit. -/
def init : RoutingISA.Code := .block [.constant 50 0,.constant 43 0,.constant 51 1,.constant 52 2]

/-- Reject a nonbinary word. A one increments the doubled accumulator. -/
def appendBit : RoutingISA.Code := .ifLt 54 52
  (.ifEq 54 51 (.binary .add 43 43 51) .nop) .reject

/-- Read the next reverse-indexed input word and double the accumulated prefix. -/
def fetchBit : RoutingISA.Code := .block [.binary .sub 53 41 51,.binary .sub 53 53 50,
  .binary .add 53 24 53,.load 54 53,.binary .add 43 43 43]

/-- Read one addressed source word, starting at the most significant position. -/
def step : RoutingISA.Code := .seq fetchBit (.seq appendBit (.binary .add 50 50 51))

/-- The final unsigned comparison rejects unused ranks. -/
def reader : RoutingISA.Code := .seq init (.seq (.whileLt 50 41 step) (requireLt 43 42))

private theorem append_eval (p : Arg → ℕ) (mem : ℕ → ℕ) (reg : Reg → ℕ)
    (one : reg 51 = 1) (two : reg 52 = 2) :
    appendBit.evalNat p mem reg =
      if reg 54 = 1 then Function.update reg 43 (reg 43+1) else reg := by
  by_cases h : reg 54 = 1 <;> simp [appendBit,Code.evalNat,addressOp,one,two,h]

private theorem append_safe {w : ℕ} (p : Arg → ℕ) (mem : ℕ → ℕ) (reg : Reg → ℕ)
    (one : reg 51 = 1) (two : reg 52 = 2) (fits : reg 54 = 1 → reg 43+1 < 2^w) :
    appendBit.safeReadOnly w p mem reg ↔ reg 54 < 2 := by
  by_cases h : reg 54 = 1
  · simp [appendBit,Code.safeReadOnly,addressOpFits,one,two,h,fits h]
  · simp [appendBit,Code.safeReadOnly,one,two,h]

private theorem append_fit {w : ℕ} (p : Arg → ℕ) (mem : ℕ → ℕ) (reg : Reg → ℕ)
    (one : reg 51 = 1) (two : reg 52 = 2) (fits : reg 54 = 1 → reg 43+1 < 2^w) :
    appendBit.relaxReject.safeReadOnly w p mem reg := by
  by_cases h : reg 54 = 1
  · simp [appendBit,Code.relaxReject,Code.safeReadOnly,addressOpFits,one,two,h,fits h]
  · simp [appendBit,Code.relaxReject,Code.safeReadOnly,one,two,h]

private structure At (mem : ℕ → ℕ) (base width count i : ℕ) (z : NatState) : Prop where
  memory : z.mem = mem
  packet : z.reg 24 = base
  bits : z.reg 41 = width
  choices : z.reg 42 = count
  ordinal : z.reg 43 = (decoded mem base width).val / 2^(width-i)
  cursor : z.reg 50 = i
  one : z.reg 51 = 1
  two : z.reg 52 = 2

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem step_test (mem : ℕ → ℕ) (base width count i : ℕ) (s : Bank w) (m : Memory w)
    (room : base+width ≤ 2^w) (word : width ≤ w) (hi : i < width)
    (hs : At mem base width count i (.ofWords s m)) :
    TestRun pub mac step s m step.slots (mem (base+(width-1-i)) < 2) (At mem base width count (i+1)) := by
  let k := width-1-i
  let q := (decoded mem base width).val
  let a := q/2^(k+1)
  let x := mem (base+k)
  have h24 : readings s 24 = base := hs.packet
  have h41 : readings s 41 = width := hs.bits
  have h42 : readings s 42 = count := hs.choices
  have prev : k+1 = width-i := by dsimp [k]; omega
  have h43 : readings s 43 = a := by change readings s 43 = q/2^(k+1); rw [prev]; exact hs.ordinal
  have h50 : readings s 50 = i := hs.cursor
  have h51 : readings s 51 = 1 := hs.one
  have h52 : readings s 52 = 2 := hs.two
  have hm : readings m = mem := hs.memory
  have hk : k < width := by dsimp [k]; omega
  have pfit : base+k < 2^w := by omega
  have ifit : i+1 < 2^w := lt_of_le_of_lt hi (h41 ▸ (s 41).isLt)
  have qfit : q < 2^w := (decoded mem base width).isLt.trans_le (Nat.pow_le_pow_right (by decide) word)
  have readBit := digit mem base width k hk
  have next : a+a+(if x = 1 then 1 else 0) = q/2^k := by
    rw [show (if x = 1 then 1 else 0) = q/2^k%2 from readBit]
    dsimp [a]
    rw [pow_succ,← Nat.div_div_eq_div_mul]
    omega
  have nfit : q/2^k < 2^w := (Nat.div_le_self ..).trans_lt qfit
  have dbl : a+a < 2^w := by omega
  have plus : x = 1 → a+a+1 < 2^w := by intro hx; rw [ite_eq_left hx] at next; omega
  let t := fetchBit.evalNat (readings pub) (readings m) (readings s)
  have ht : t = Function.update (Function.update (Function.update (readings s) 53 (base+k)) 54 x) 43 (a+a) := by
    simp (config := {decide := true}) [t,fetchBit,Code.block,Code.evalNat,addressOp,h24,h41,h50,h51,h43,hm,k,x]
  have t54 : t 54 = x := by simp (config := {decide := true}) [ht]
  have t43 : t 43 = a+a := by simp [ht]
  have t51 : t 51 = 1 := by simp (config := {decide := true}) [ht,h51]
  have t52 : t 52 = 2 := by simp (config := {decide := true}) [ht,h52]
  have ok := append_safe (w := w) (readings pub) (readings m) t t51 t52 (by rw [t54,t43]; exact plus)
  have fit := append_fit (w := w) (readings pub) (readings m) t t51 t52 (by rw [t54,t43]; exact plus)
  have vals := append_eval (readings pub) (readings m) t t51 t52
  rw [t54,t43] at vals
  rw [t54] at ok
  have small : 1 ≤ width := by omega
  have sub : i ≤ width-1 := by omega
  change base+(width-1-i) < 2^w at pfit
  have same : width-(i+1) = k := by dsimp [k]; omega
  have fetch : fetchBit.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [fetchBit,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,
      h24,h41,h50,h51,h43,pfit,small,sub,dbl]
  let z := appendBit.evalNat (readings pub) (readings m) t
  have zz : z = Function.update t 43 (q/2^k) := by
    dsimp only [z]
    rw [vals,← next]
    by_cases hx : x = 1
    · simp [hx]
    · simp [hx,← t43]
  have inc : addressOpFits w .add (z 50) (z 51) := by
    simpa (config := {decide := true}) [zz,ht,addressOpFits,h50,h51] using ifit
  apply CubeLengths.readTest _ s m _ _ (by decide)
  · change fetchBit.safeReadOnly w _ _ _ ∧ appendBit.relaxReject.safeReadOnly w _ _ t ∧
      addressOpFits w .add ((appendBit.relaxReject.evalNat (readings pub) (readings m) t) 50)
        ((appendBit.relaxReject.evalNat (readings pub) (readings m) t) 51)
    exact ⟨fetch,fit,by simpa only [Code.evalNat_relaxReject] using inc⟩
  · change (fetchBit.safeReadOnly w _ _ _ ∧ appendBit.safeReadOnly w _ _ t ∧
      addressOpFits w .add (z 50) (z 51)) ↔ x < 2
    simp only [fetch,ok,inc,true_and,and_true]
  · let out := Function.update z (50 : Reg) (z 50+z 51)
    change At mem base width count (i+1) ⟨out,readings m⟩
    refine ⟨hm,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp (config := {decide := true}) [out,zz,ht,h24,h41,h42,h50,h51,h52,same,q]

/-- Registers changed by the selector reader. All other words survive. -/
def Scratch (j : Reg) : Prop := j = 43 ∨ j = 50 ∨ j = 51 ∨ j = 52 ∨ j = 53 ∨ j = 54

private theorem keeps (j : Reg) (h : ¬ Scratch j) : reader.keeps j = true := by
  simp only [Scratch,not_or] at h
  obtain ⟨h43,h50,h51,h52,h53,h54⟩ := h
  simp [reader,step,fetchBit,appendBit,init,requireLt,Code.block,Code.keeps,h43,h50,h51,h52,h53,h54]

/-- The actual fixed selector reader returns exactly on valid binary, in-range
inputs and outputs the precise rank. The two static words are the selector bit
width and count. Registers outside the declared scratch bank and all memory survive. -/
theorem reader_run (s : Bank w) (m : Memory w) (base width count : ℕ)
    (hb : readings s 24 = base) (hw : readings s 41 = width) (hc : readings s 42 = count)
    (two : 2 < 2^w) (word : width ≤ w) (room : base+width ≤ 2^w) :
    TestRun pub mac reader s m (init.slots+width*(step.slots+1)+1+(requireLt 43 42).slots)
      (Valid (readings m) base width count) (fun z => z.mem = readings m ∧
        z.reg 43 = (decoded (readings m) base width).val ∧ ∀ j, ¬ Scratch j → z.reg j = readings s j) := by
  let mem := readings m
  let I := At mem base width count
  let good i := mem (base+(width-1-i)) < 2
  have one : 1 < 2^w := by omega
  have zero : (decoded mem base width).val/2^width = 0 := Nat.div_eq_of_lt (decoded mem base width).isLt
  have start : TestRun pub mac init s m init.slots True (I 0) := by
    apply CubeLengths.readTest _ s m _ _ (by decide)
    · change init.safeReadOnly _ _ _ _
      simp [init,Code.block,Code.safeReadOnly,one,two]
    · simp [init,Code.block,Code.safeReadOnly,one,two]
    · refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [init,Code.block,Code.evalNat,hb,hw,hc,zero]
  have loop (u : Bank w) (mu : Memory w) (hs : I 0 (.ofWords u mu)) :
      TestRun pub mac (.whileLt 50 41 step) u mu (width*(step.slots+1)+1)
        (∀ j < width, mem (base+j) < 2) (I width) := by
    apply (test_counted_loop 50 41 step width (fun _ => step.slots) good I
      (fun _ _ hz => ⟨hz.cursor,hz.bits⟩) (fun i hi t mt hz => step_test mem base width count i t mt
        room word hi hz) 0 (Nat.zero_le _) u mu hs).mono (by simp) ?_ (fun _ hz => hz)
    constructor
    · intro h j hj
      have rev : width-1-(width-1-j) = j := by omega
      simpa only [good,rev] using h (width-1-j) (Nat.zero_le _) (by omega)
    · intro h j _ hj
      exact h (width-1-j) (by omega)
  have finish (u : Bank w) (mu : Memory w) (hs : I width (.ofWords u mu)) :
      TestRun pub mac (requireLt 43 42) u mu (requireLt 43 42).slots
        ((decoded mem base width).val < count) (I width) := by
    have h43 : readings u 43 = (decoded mem base width).val := by simpa [NatState.ofWords] using hs.ordinal
    have h42 : readings u 42 = count := hs.choices
    apply CubeLengths.readTest _ u mu _ _ (by decide)
    · simp [requireLt,Code.relaxReject,Code.safeReadOnly]
    · simp [requireLt,Code.safeReadOnly,h42,h43]
    · simpa [NatState.ofWords,requireLt,Code.evalNat] using hs
  have all := (start.seq fun u mu hz => (loop u mu hz).seq finish).mono
    (cost' := init.slots+width*(step.slots+1)+1+(requireLt 43 42).slots)
    (ok' := Valid mem base width count) (Q := I width) (by omega) (by simp [Valid]) (fun _ hp => hp)
  have post {es t mt} (r : Runs pub mac reader s m es t mt) (h : I width (.ofWords t mt)) :
      readings mt = mem ∧ readings t 43 = (decoded mem base width).val ∧
        ∀ j, ¬ Scratch j → readings t j = readings s j :=
    ⟨h.memory,by simpa [NatState.ofWords] using h.ordinal,fun j hj => congrArg Fin.val (r.keepsReg (keeps j hj))⟩
  constructor
  · intro valid
    obtain ⟨es,t,mt,r,cap,h⟩ := all.complete valid
    exact ⟨es,t,mt,r,cap,post r h⟩
  · intro es t mt r
    obtain ⟨valid,h⟩ := all.sound r
    exact ⟨valid,post r h⟩

open Tally

variable {n K h : ℕ}

/-- Concrete physical bits of an actual selector in its fixed-width prefix. -/
def Stored (mem : ℕ → ℕ) (base : ℕ) (u : Selector n K h) : Prop :=
  ∀ j : Fin (selectorWidth n K h), mem (base+j.val) =
    (wordBits _ ⟨(selectorOrder n K h u).val,
      (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ j).toNat

/-- The RAM prefix decodes to the selector's actual mixed-radix rank. -/
theorem Stored.rank {mem : ℕ → ℕ} {base : ℕ} {u : Selector n K h} (stored : Stored mem base u) :
    (decoded mem base (selectorWidth n K h)).val = (selectorOrder n K h u).val := by
  let x : Word (selectorWidth n K h) := ⟨(selectorOrder n K h u).val,
    (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩
  have e : decoded mem base (selectorWidth n K h) = x := by
    apply (VPVNP.RAMSerialization.wordBits _).injective
    rw [decoded,Equiv.apply_symm_apply]
    funext j
    rw [stored j]
    change decide ((wordBits _ x j).toNat=1) = wordBits _ x j
    cases wordBits _ x j <;> decide
  exact congrArg Fin.val e

/-- The accepted raw prefixes are exactly the unique encodings of valid physical
selectors, including an empty range, a zero-bit field, and unused binary codes. -/
theorem valid_iff_existsUnique (mem : ℕ → ℕ) (base : ℕ) :
    Valid mem base (selectorWidth n K h) (Fintype.card (Selector n K h)) ↔
      ∃! u : Selector n K h, Stored mem base u := by
  constructor
  · rintro ⟨bits,rank⟩
    let v := decoded mem base (selectorWidth n K h)
    let u := (selectorOrder n K h).symm ⟨v.val,rank⟩
    have he : (selectorOrder n K h u).val = v.val := by simp [u]
    refine ⟨u,fun j => ?_,fun t ht => (selectorOrder n K h).injective (Fin.ext (ht.rank.symm.trans he.symm))⟩
    have wordEq : (⟨(selectorOrder n K h u).val,he ▸ v.isLt⟩ : Word (selectorWidth n K h)) = v := Fin.ext he
    change mem (base+j.val) = (VPVNP.RAMSerialization.wordBits (selectorWidth n K h)
      ⟨(selectorOrder n K h u).val,he ▸ v.isLt⟩ j).toNat
    rw [wordEq]
    have hb := bits j.val j.isLt
    have e : wordBits _ v j = decide (mem (base+j.val)=1) := congrFun ((VPVNP.RAMSerialization.wordBits _).apply_symm_apply _) j
    rw [e]
    by_cases one : mem (base+j.val)=1 <;> simp [one]
    omega
  · rintro ⟨u,stored,_⟩
    refine ⟨fun j hj => ?_,stored.rank ▸ (selectorOrder n K h u).isLt⟩
    rw [stored ⟨j,hj⟩]
    exact Nat.lt_succ_of_le (Bool.toNat_le _)

/-- On a physical selector bank, the checked native reader returns its true
ordinal to the packet decoder while preserving its caller's data. -/
theorem physical_run (s : Bank w) (m : Memory w) (base : ℕ) (u : Selector n K h)
    (stored : Stored (readings m) base u)
    (hb : readings s 24 = base) (hw : readings s 41 = selectorWidth n K h)
    (hc : readings s 42 = Fintype.card (Selector n K h)) (two : 2 < 2^w)
    (room : base+selectorWidth n K h ≤ 2^w) :
    BoundedRun pub mac reader s m (init.slots+selectorWidth n K h*(step.slots+1)+1+(requireLt 43 42).slots)
      (fun z => z.mem = readings m ∧ z.reg 43 = (selectorOrder n K h u).val ∧
        ∀ j, ¬ Scratch j → z.reg j = readings s j) := by
  have word : selectorWidth n K h ≤ w := Nat.clog_le_of_le_pow (hc ▸ (s 42).isLt.le)
  have run := reader_run (pub := pub) (mac := mac) s m base _ _ hb hw hc two word room
  have valid : Valid (readings m) base (selectorWidth n K h) (Fintype.card (Selector n K h)) := by
    refine ⟨fun j hj => ?_,stored.rank ▸ (selectorOrder n K h u).isLt⟩
    rw [stored ⟨j,hj⟩]
    exact Nat.lt_succ_of_le (Bool.toNat_le _)
  exact (run.complete valid).mono le_rfl (fun _ hz => ⟨hz.1,hz.2.1.trans stored.rank,hz.2.2⟩)

end Cube.SelectorRead

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPaddingLayout

/-! # Runtime header and arithmetic layout for the physical padding check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM HostScatter

/-- Public quantities cached once, prior to traversing the directed label pairs. -/
structure Layout where
  /-- Address of the public RAM frame. -/
  frame : ℕ
  /-- Number of symbols at the selected product axis. -/
  groups : ℕ
  /-- Number of whole product labels. -/
  labels : ℕ
  /-- Positional radix power at the selected axis. -/
  place : ℕ
  /-- Base of the symbol-to-team owner table. -/
  owners : ℕ
  /-- Base of the actual occupied-width table for directed bins. -/
  widths : ℕ
  /-- Base of the three-word kind, packet and vertex directory. -/
  triples : ℕ
  /-- Base of the resident singleton bit bank. -/
  singles : ℕ
  /-- Base of the resident packet bit banks. -/
  packets : ℕ
  /-- Number of packet-sized blocks allocated per bin. -/
  blocks : ℕ
  /-- Width of one reserved block. -/
  bc : ℕ
  /-- Distance between successive packet banks. -/
  bankWidth : ℕ
  /-- Selector prefix before the first demand lane. -/
  selectorWidth : ℕ
  /-- Numeric identifier of the executing team. -/
  team : ℕ

/-- Cache contents decoded from the published frame and declaration. -/
def Layout.fromFrame (frame : ℕ) (m : ℕ → ℕ) : Layout :=
  let H := m (frame+63)
  ⟨frame,m (frame+59),m (frame+56),m (m (frame+62)+m (H+5)),m (frame+77),m (frame+57),m (frame+91),
    m (frame+88),m (H+8),m (H+7),m (frame+61),m (frame+93),m (frame+94),m frame⟩

/-- Number of ordered label pairs. -/
def Layout.count (l : Layout) := l.labels*l.labels

/-- Size of the reserved directed bin. -/
def Layout.stride (l : Layout) := l.blocks*l.bc

/-- Input and output owner read the source and target digits respectively. -/
def Layout.label (l : Layout) (key : ℕ) (side : Bool) := if side then key%l.labels else key/l.labels

/-- Physical address of the group-owner lookup. -/
def Layout.ownerAt (l : Layout) (key : ℕ) (side : Bool) := l.owners+(l.label key side/l.place)%l.groups

/-- Physical group assignment of the selected endpoint. -/
def Layout.owner (l : Layout) (m : ℕ → ℕ) (key : ℕ) (side : Bool) := m (l.ownerAt key side)

/-- The cached physical host address routine is applied from the occupied width to
the end of this bin. Its destination is unused by this read-only verification. -/
def Layout.fields (l : Layout) (m : ℕ → ℕ) (key : ℕ) (side : Bool) : BitFields :=
  let used := m (l.widths+key)
  let metadata := l.triples+3*key
  ⟨l.stride-used,key,used,m metadata,m (metadata+1),m (metadata+2),side.toNat,0,
    l.singles,l.packets,l.blocks,l.bc,l.bankWidth,l.selectorWidth⟩

/-- Shared native register cache that survives both endpoint checks and cursor updates. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop :=
  z.reg 0=0 ∧ z.reg 1=1 ∧ z.reg 2=2 ∧ z.reg 3=3 ∧ z.reg 4=l.groups ∧ z.reg 5=l.count ∧
  z.reg 6=l.place ∧ z.reg 7=l.labels ∧ z.reg 8=l.owners ∧ z.reg 9=l.widths ∧ z.reg 11=l.triples ∧
  z.reg 12=l.singles ∧ z.reg 24=l.packets ∧ z.reg 25=l.blocks ∧ z.reg 26=l.bc ∧ z.reg 27=l.bankWidth ∧
  z.reg 28=l.selectorWidth ∧ z.reg 29=l.team

/-- Word bounds on the genuinely executed directory arithmetic and physical bit reads. -/
structure Layout.Fits (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop where
  groups : 0 < l.groups
  place : 0 < l.place
  labels : 0 < l.labels
  count : l.count < 2^w
  stride : l.stride < 2^w
  owner : ∀ key < l.count, ∀ side, l.ownerAt key side < 2^w
  widthAddress : ∀ key < l.count, l.widths+key < 2^w
  tripleAddress : ∀ key < l.count, l.triples+3*key+2 < 2^w
  used : ∀ key < l.count, m (l.widths+key) ≤ l.stride
  bits : ∀ key < l.count, ∀ side, l.owner m key side = l.team → (l.fields m key side).Fits w

/-- All owned endpoints pass the actual zero tests on every unused physical slot. -/
def Layout.Valid (l : Layout) (m : ℕ → ℕ) : Prop :=
  ∀ key < l.count, ∀ side, l.owner m key side = l.team →
    ∀ j < (l.fields m key side).width, m ((l.fields m key side).source j) = 0

/-- Number of physical padding slots actually assigned to this team and endpoint. -/
def Layout.assigned (l : Layout) (m : ℕ → ℕ) (key : ℕ) (side : Bool) :=
  if l.owner m key side = l.team then (l.fields m key side).width else 0

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeGroupNativeCheckedRun

/-! # Clocked accepting execution of the native group allocation and capacity check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical RoutingISA TeamScales Filter VPVNP.BurstRAM

/-- The word and frame premises of the actual three passes: histogram, greedy
assignment, and the guard over the resulting team totals. -/
structure CheckedFrame (l : Layout) (t : TeamNative.Layout) (orig : ℕ → ℕ) (wordWidth X : ℕ) : Prop where
  /-- The histogram reads its real frame and does representable arithmetic. -/
  fields : l.Fields orig
  setup : l.SetupRoom wordWidth
  fits : l.Fits wordWidth orig
  /-- Allocation and frame read by the greedy traversal. -/
  allocated : t.Allocated wordWidth
  frameFit : l.frame+77 < 2^wordWidth
  frame : t.Frame l.frame orig
  groups : t.groups = l.groups
  weights : t.weights = l.weights
  keepAssign : ∀ f ∈ ([1,74,75,76,77] : List ℕ), ∀ i < l.groups, l.frame+f ≠ l.weights+i
  /-- Native budget fields and limit calculations fit before scanning the totals. -/
  budgetFields : (⟨t.r+1,X,t.totals⟩ : TeamBudget.Layout).Fields l.frame orig
  budgetFits : (⟨t.r+1,X,t.totals⟩ : TeamBudget.Layout).Fits l.frame wordWidth
  keepBudget : ∀ f ∈ ([1,31,76] : List ℕ),
    (∀ i < l.groups, l.frame+f ≠ l.weights+i) ∧
    (∀ j : Fin (t.r+1), l.frame+f ≠ t.totals+j.val) ∧
    (∀ i < l.groups, l.frame+f ≠ t.owners+i)

/-- The rational total bound implies word-safety of the aggregate histogram.
The guard's own scalar product must be representable before its division. -/
theorem histogram_sum_fits {l : Layout} {t : TeamNative.Layout} {orig : ℕ → ℕ} {wordWidth X : ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (image : PhysicalImage l orig blocks b K h D label recv w)
    (total : (∑ s, jointCost blocks b K h D label recv w s) ≤ ((X*(t.r+1) : ℕ) : ℚ)/1024)
    (fit : (⟨t.r+1,X,t.totals⟩ : TeamBudget.Layout).Fits l.frame wordWidth) :
    ∑ i ∈ Finset.range l.groups, l.weight orig i < 2^wordWidth := by
  let cap : TeamBudget.Layout := ⟨t.r+1,X,t.totals⟩
  let mass := ∑ i ∈ Finset.range l.groups, l.weight orig i
  have eq : TeamNative.unscale mass = ∑ s, jointCost blocks b K h D label recv w s := by
    simp only [mass,← Fin.sum_univ_eq_sum_range,TeamNative.unscale,Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    change TeamNative.unscale (l.weight orig s.val) = _
    rw [image.weight_eq,TeamNative.unscale_scaledWeight]
    rfl
  have bounded : mass ≤ cap.totalLimit := (cap.le_totalLimit mass).mpr (by
    rw [eq]
    simpa only [cap,Nat.cast_mul] using total)
  exact bounded.trans_lt ((Nat.div_le_self ..).trans_lt fit.allScaled)

/-- End-to-end positive execution, with all writes and the cost of the final
memory-preserving test. -/
theorem checked_run_of_capacity {wordWidth : ℕ} (pub : Arg → Word wordWidth)
    (mac : TeamOpcode.Macros wordWidth 8) (regs : Bank wordWidth) (m : Memory wordWidth)
    (l : Layout) (t : TeamNative.Layout) (X : ℕ) (base : readings pub 0 = l.frame)
    (setup : CheckedFrame l t (readings m) wordWidth X)
    (sumFits : ∑ i ∈ Finset.range l.groups, l.weight (readings m) i < 2^wordWidth)
    (capacity : ∀ next, ScheduleResult l t (readings m) next →
      (⟨t.r+1,X,t.totals⟩ : TeamBudget.Layout).Passes next) :
    BoundedRun pub mac checkedSchedule regs m
      (ticks l+TeamNative.assignmentTicks t + (TeamBudget.setup.slots+(t.r+1)*(TeamBudget.row.slots+1)+1))
      (fun z => ScheduleResult l t (readings m) z.mem) := by
  let budget : TeamBudget.Layout := ⟨t.r+1,X,t.totals⟩
  have first := run_schedule pub mac l t regs m base setup.fields setup.setup setup.fits setup.allocated
    setup.frameFit setup.frame setup.groups setup.weights setup.keepAssign sumFits
  have test := checked_test pub mac l t regs m X first budget rfl
    (base ▸ setup.budgetFields) (base ▸ setup.budgetFits) (base ▸ setup.keepBudget)
  obtain ⟨_,_,mt,_,_,result⟩ := first
  exact test.complete ((result.passes_iff X).mp (capacity (readings mt) result))

universe u v

/-- Fix a genuine cube format. On each passing declaration at every sufficiently
large processor length, the actual public group schedule executes and accepts.
The threshold precedes the choice of team size, delivery type, layout and state. -/
theorem PacketFormat.eventually_checked_run {F : Type u} [Field F] {n : ℕ} {η α ξ : ℝ}
    (p : PacketFormat F n η) (hη : 0 < η) (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (hα : 0 < α) (hξ : ξ < α/3) (hgap : 8*α*(n+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (r wordWidth : ℕ) (l : Layout) (t : TeamNative.Layout) (blocks : ℕ)
      (pub : Arg → Word wordWidth) (mac : TeamOpcode.Macros wordWidth 8) (regs : Bank wordWidth) (m : Memory wordWidth)
      (A : Type v) [Fintype A] (D : LengthDeclaration n l.groups) (select : Packet n l.groups blocks → Selector n p.K p.h)
      (label : Fin l.cells → Label (n+1) l.groups) (recv : A → Fin l.cells) (w : A → ℕ),
      1 ≤ r → (t.r+1 : ℝ) ≤ (k : ℝ)^(2*α) → l.groups = alphabet α k →
      blocks = blocksFor (exterior ξ r k*(t.r+1) : ℕ) (p.h*p.b) (l.groups^(n+1)) →
      readings pub 0 = l.frame → CheckedFrame l t (readings m) wordWidth (exterior ξ r k) →
      PhysicalImage l (readings m) blocks p.b p.K p.h D label recv w → passesLengths p.b p.s select D →
      (∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits w => recv j.1) u) label ≤
        4*((exterior ξ r k*(t.r+1) : ℕ) : ℝ)/((l.groups^(n+1) : ℕ) : ℝ)) →
      (∑ a, w a) ≤ 3*(t.r+1)*r*literal α k →
      BoundedRun pub mac checkedSchedule regs m
        (ticks l+TeamNative.assignmentTicks t + (TeamBudget.setup.slots+(t.r+1)*(TeamBudget.row.slots+1)+1))
        (fun z => ScheduleResult l t (readings m) z.mem) := by
  have gap : 8*α*((n+1 : ℕ) : ℝ) < 1-ξ := by simpa only [Nat.cast_add,Nat.cast_one] using hgap
  filter_upwards [p.eventually_budget_passes hη fixed hα hξ hgap,
    eventually_group_charge_room hα hξ (n+1) (p.h*p.b) p.expansion p.blockPositive gap] with k cap room
  intro r wordWidth l t blocks pub mac regs m A _ D select label recv w hr hR groups blockCount base frame
    image pass balanced volume
  obtain ⟨small,_,pad,data⟩ := room r (t.r+1) hr (by omega) (by exact_mod_cast hR)
  rw [← groups] at small pad
  rw [← blockCount] at pad
  have total := sum_jointCost_le_volume (label := label) (recv := recv) p.s select pass
    (exterior ξ r k*(t.r+1)) frame.fits.positive η hη.le fixed p.width p.selector
    (by simpa only [Nat.cast_add,Nat.cast_one] using small) pad (data _ volume)
  apply checked_run_of_capacity pub mac regs m l t (exterior ξ r k) base frame
    (histogram_sum_fits image total frame.budgetFits)
  exact fun next result => cap r l t blocks (readings m) next A D select label recv w hr hR groups blockCount
    result image pass balanced volume

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedVertexPrepare

/-! # Computing the grouping bit and loop scales at a packet

The endpoint symbols and the orientation are supplied by the physical packet
decoder. A team compares its own grouping symbol to the upper endpoint, flips
the first coordinate on reversed packets, and builds both powers of two by
a scan of the fixed number of cube coordinates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.VertexIndex VPVNP.BurstRAM

/-- Group owner in 39, proposed grouping coordinate in 40, cube dimension
minus one in 48. The upper group and orientation come from packet registers
15 and 25. This initialization leaves the selector and packet base in place. -/
def shapeSetup : Code := .block [
  .constant 50 0, .constant 51 1, .constant 52 2, .copy 44 51, .copy 46 51,
  .ifEq 39 15 (.copy 45 51) (.copy 45 50),
  .ifEq 40 50 (.ifEq 25 51 (.binary .sub 45 51 45) .nop) .nop]

/-- Double the full half-cube count at each coordinate and the grouping place
only while below the declared grouping coordinate. -/
def shapeBody : Code := .block [
  .binary .mul 46 52 46, .ifLt 50 40 (.binary .mul 44 52 44) .nop, .binary .add 50 50 51]

/-- Prepare the inserted-bit arithmetic from the group and packet words. -/
def prepareShape : Code := .seq shapeSetup (.whileLt 50 48 shapeBody)

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- The actual native computation of the owner bit, half-cube count, and
grouping place, with a fixed number of instructions per coordinate. -/
theorem prepareShape_run {n d blocks : ℕ} (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (s : Bank w) (m : Memory w)
    (upper : (s 15).val = (p.1.1 i).val.2.val) (ori : (s 25).val = p.1.2.toNat)
    (group : (s 39).val = (groupSymbol p i high).val) (coord : (s 40).val = i.val)
    (dim : (s 48).val = n) (capacity : 2^n < 2^w) (two : 2 < 2^w) :
    BoundedRun pub macros prepareShape s m (shapeSetup.slots+n*(shapeBody.slots+1)+1) fun z =>
      z.reg 44 = 2^i.val ∧ z.reg 45 = (ownerBit i p.1.2 high).toNat ∧ z.reg 46 = 2^n ∧
      z.mem = readings m ∧ (∀ r : Reg, r.val < 44 → z.reg r = (s r).val) ∧ z.reg 47 = (s 47).val := by
  let inv (k : ℕ) (z : NatState) := z.reg 50 = k ∧ z.reg 48 = n ∧ z.reg 51 = 1 ∧ z.reg 52 = 2 ∧
    z.reg 44 = 2^(min k i.val) ∧ z.reg 45 = (ownerBit i p.1.2 high).toNat ∧ z.reg 46 = 2^k ∧
    z.mem = readings m ∧ (∀ r : Reg, r.val < 44 → z.reg r = (s r).val) ∧ z.reg 47 = (s 47).val
  have cond : ((s 39).val = (s 15).val) ↔ high = true := by
    rw [upper, group]
    cases high with
    | false => exact iff_of_false (Nat.ne_of_lt (p.1.1 i).property) (by decide)
    | true => simp [groupSymbol]
  have hi : i.val = 0 ↔ i = 0 := Fin.val_eq_zero_iff
  have init : BoundedRun pub macros shapeSetup s m shapeSetup.slots (inv 0) := by
    let st := NatState.ofWords s m
    have hw : w ≠ 0 := by rintro rfl; norm_num at two
    have safe : shapeSetup.fixedSafe w (readings pub) st := by
      cases high <;> cases hh : p.1.2 <;> by_cases h : i.val = 0 <;>
        simp (config := {decide := true}) [shapeSetup, Code.block, Code.fixedSafe, Code.fixedEval,
          Code.evalNat, Code.safeReadOnly, addressOpFits, st, NatState.ofWords, readings, cond, coord, ori, hh, h, hw, two]
    apply (shapeSetup.runFixed pub macros s m safe).mono le_rfl
    intro z he
    subst z
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun r hr => shapeSetup.fixedEval_protected _ _ (by decide) r hr, ?_⟩ <;>
      cases high <;> cases hh : p.1.2 <;> by_cases h : i.val = 0 <;>
      simp (config := {decide := true}) [shapeSetup, Code.block, Code.fixedEval, Code.evalNat, addressOp,
        dim, ownerBit, ← hi, hh, h, NatState.ofWords, readings, cond, coord, ori]
  have step (k : ℕ) (hk : k < n) (u : Bank w) (mm : Memory w) (hp : inv k (.ofWords u mm)) :
      BoundedRun pub macros shapeBody u mm shapeBody.slots (inv (k+1)) := by
    let st := NatState.ofWords u mm
    rcases hp with ⟨h50,h48,h51,h52,h44,h45,h46,hmem,hrest,h47⟩
    have h40 := (hrest 40 (by decide)).trans coord
    have fit : 2^(k+1) < 2^w := (Nat.pow_le_pow_right (by decide) hk).trans_lt capacity
    have inc : k+1 < 2^w := (show k+1 ≤ n from hk).trans_lt (Nat.lt_two_pow_self.trans capacity)
    have fd : 2 * 2^(min k i.val) < 2^w := by
      rw [← pow_succ']; exact (Nat.pow_le_pow_right (by decide) (by omega : min k i.val+1 ≤ k+1)).trans_lt fit
    rw [pow_succ'] at fit
    have safe : shapeBody.fixedSafe w (readings pub) st := by
      by_cases hl : k < i.val <;>
        simp (config := {decide := true}) [shapeBody, Code.block, Code.fixedSafe, Code.fixedEval,
          Code.evalNat, Code.safeReadOnly, addressOp, addressOpFits, st, h50,h51,h52,h40,h44,h46,hl,fit,fd,inc]
    apply (shapeBody.runFixed pub macros u mm safe).mono le_rfl
    intro z he
    subst z
    have hnext : 2^min (k+1) i.val = if k < i.val then 2*2^min k i.val else 2^min k i.val := by
      by_cases hl : k < i.val
      · simp [hl, Nat.min_eq_left hl.le, pow_succ']
      · simp [hl, Nat.min_eq_right (by omega : i.val ≤ k+1), Nat.min_eq_right (by omega : i.val ≤ k)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun r hr => (shapeBody.fixedEval_protected _ st (by decide) r hr).trans (hrest r hr), ?_⟩ <;>
      by_cases hl : k < i.val <;>
      simp (config := {decide := true}) [shapeBody, Code.block, Code.fixedEval, Code.evalNat,
        addressOp, h50,h48,h51,h52,h40,h44,h45,h46,hmem,h47,hnext,hl,pow_succ']; omega
  exact (init.seq fun u mm hu => run_counted_loop pub macros 50 48 shapeBody n shapeBody.slots inv
    (fun _ _ hp => ⟨hp.1,hp.2.1⟩) step 0 (Nat.zero_le _) u mm hu).mono (by simp; omega)
    fun _ hp => by
      rcases hp with ⟨_,_,_,_,h44,h45,h46,mem,rest,h47⟩
      exact ⟨(by simpa [Nat.min_eq_right (by omega : i.val ≤ n)] using h44), h45,h46,mem,rest,h47⟩

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterLayout

/-! # The scatter layout for an owned side of a physical cube packet

At each reserved endpoint the team guesses just the bits of its own demands.
A directed supply crossing the cut is copied from the shared group-pair list,
and a supply inside the group is guessed just once for both incident vertices.
Only positions below the selected edge width are used. The fixed table for a
selector, grouping coordinate and forced corner bit is independent of the input size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Tally VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM

variable {n b h K s : ℕ}

/-- Addressed positions of the two rectangles following a packet selector. -/
abbrev BodySlot (n b h s : ℕ) := (Ends n × Fin (h*b)) ⊕ (Edge (n+1) × Fin (h*s))

/-- Width of the demand and supply rectangles. -/
def bodyWidth (n b h s : ℕ) := Fintype.card (Ends n)*(h*b)+Fintype.card (Edge (n+1))*(h*s)

/-- Consecutive rectangle addresses following the selector use the native edge and end orders. -/
def bodyOrder (n b h s : ℕ) : BodySlot n b h s ≃ Fin (bodyWidth n b h s) :=
  (Equiv.sumCongr (((endOrder n).prodCongr (Equiv.refl _)).trans finProdFinEquiv)
    (((edgeOrder (n+1)).prodCongr (Equiv.refl _)).trans finProdFinEquiv)).trans finSumFinEquiv

/-- An end's rectangular index agrees with the public bank offset. -/
theorem bodyOrder_end (e : Ends n) (j : Fin (h*b)) :
    selectorWidth n K h+(bodyOrder n b h s (.inl (e,j))).val = demandOffset n b h K e j := by
  change selectorWidth n K h+(j.val+(h*b)*(endOrder n e).val) = _+_*_+_
  ring

/-- A supply's reserved slot agrees with the table lookup's edge address. -/
theorem bodyOrder_supply (e : Edge (n+1)) (j : Fin (h*s)) :
    selectorWidth n K h+(bodyOrder n b h s (.inr (e,j))).val = supplyOffset n b h K s e j.val := by
  change selectorWidth n K h+(Fintype.card (Ends n)*(h*b)+(j.val+(h*s)*(edgeOrder (n+1) e).val)) = (_+_)+_*_+_
  ring

/-- The shared selector prefix uses the little-endian order expected by the lookup. -/
def selectorPositions (u : Selector n K h) : List Position :=
  List.ofFn fun j : Fin (selectorWidth n K h) => Position.selector
    (VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
      (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ j)

/-- Placement and input bit of a single position of the two rectangles. -/
def ownedPosition (u : Selector n K h) (i : Fin (n+1)) (bit : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    BodySlot n b h s → Position
  | .inl (e,j) =>
    if finTwoEquiv ((if e.2 then stop e.1 else start e.1) i) = bit
    then .localBit (x e j) else .unused
  | .inr (e,j) =>
    if hj : j.val < payload (onEdge s) u.2 e then
      if e.2 = i then .crossing (z e ⟨j.val,hj⟩)
      else if finTwoEquiv (e.1 i) = bit then .localBit (z e ⟨j.val,hj⟩) else .unused
    else .unused

/-- The expected routed or private source at every bank offset after the selector. -/
def bodyPositions (u : Selector n K h) (i : Fin (n+1)) (bit : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    List Position := List.ofFn fun j => ownedPosition u i bit x z ((bodyOrder n b h s).symm j)

/-- The fixed source modes depend on the decoded selector and chosen group only. -/
def bodyModes (b s : ℕ) (u : Selector n K h) (i : Fin (n+1)) (bit : Bool) : List Mode :=
  (bodyPositions (b := b) (s := s) u i bit (fun _ _ => false) (fun _ _ => false)).map
    (fun p => p.digit.mode)

/-- The mode table physically inserted in the instruction program applies to all assignments. -/
theorem bodyModes_eq (u : Selector n K h) (i : Fin (n+1)) (bit : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    (bodyPositions u i bit x z).map (fun p => p.digit.mode) = bodyModes b s u i bit := by
  simp only [bodyModes,bodyPositions,List.map_ofFn,Function.comp_def]
  congr 1
  funext j
  cases (bodyOrder n b h s).symm j with
  | inl q => rcases q with ⟨e,k⟩; simp only [ownedPosition]; split_ifs <;> rfl
  | inr q => rcases q with ⟨e,k⟩; simp only [ownedPosition]; split_ifs <;> rfl

/-- The scatter creates all and only the data required to look up an owned vertex. -/
theorem image_vertexAt {w : ℕ} (hw : 0 < w) (base : ℕ) (m : Memory w) (u : Selector n K h)
    (i : Fin (n+1)) (bit : Bool) (v : Vertex (n+1)) (hv : finTwoEquiv (v i) = bit)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    let sel := image (selectorPositions u) base m
    let out := image (bodyPositions u i bit x z) (base+selectorWidth n K h) sel
    VertexAt out base u v x z := by
  intro sel out
  have bitval (t : Bool) : (wordBit w t).val = t.toNat := by
    apply Nat.mod_eq_of_lt
    have h : 1 < 2^w := one_lt_pow₀ (by decide) hw.ne'
    exact t.toNat_le.trans_lt h
  have body {q : BodySlot n b h s} {t : Bool} (hq : (ownedPosition u i bit x z q).value = some t) :
      (out (base+selectorWidth n K h+(bodyOrder n b h s q).val)).val = t.toNat := by
    let j := bodyOrder n b h s q
    have len : (bodyPositions u i bit x z).length = bodyWidth n b h s := List.length_ofFn
    have h := image_at (bodyPositions u i bit x z) (base+selectorWidth n K h) sel
      ⟨j.val, by rw [len]; exact j.isLt⟩ (b := t) (by simpa [bodyPositions,j] using hq)
    exact (congrArg Fin.val h).trans (bitval _)
  constructor
  · intro j
    have len : (selectorPositions u).length = selectorWidth n K h := List.length_ofFn
    change (image _ _ sel _).val = _
    rw [image_outside _ _ _ (Or.inl (by have := j.isLt; omega))]
    have hj := image_at (selectorPositions u) base m ⟨j.val,by rw [len]; exact j.isLt⟩
      (b := VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
        (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ j)
      (by simp [selectorPositions,Position.value])
    exact (congrArg Fin.val hj).trans (bitval _)
  · intro e he j
    rw [← bodyOrder_end (s := s) e j, ← Nat.add_assoc]
    apply body
    simp [ownedPosition,he,hv,Position.value]
  · intro e he j
    let k : Fin (h*s) := ⟨j.val,j.isLt.trans_le (supplyWidth_le u e s)⟩
    rw [show j.val = k.val from rfl,← bodyOrder_supply (b := b) e k,← Nat.add_assoc]
    apply body
    simp only [ownedPosition,show k.val < payload (onEdge s) u.2 e from j.isLt,dite_eq_left]
    by_cases hi : e.2 = i
    · simp [hi,Position.value,k]
    · have localBit : finTwoEquiv (e.1 i) = bit := by
        obtain he | he := he
        · simpa [he] using hv
        · have eq : head e i = e.1 i := by simp [head, step, Pi.single_eq_of_ne (Ne.symm hi)]
          rw [← eq,he,hv]
      simp [hi,localBit,Position.value,k]

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISARowAccumPhysical

/-! # Native row totals for the actual selected packet and singleton

A packet decodes its selector into scratch words and tallies their directions.
The row postcondition gives the genuine physical crossing count, while the
decoded edge ordinals remain available for subsequent local vertex processing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RowAccum

open RoutingISA VPVNP.BurstRAM Physical Tally

/-- Decode the whole physical selector, then accumulate the actual local crossing widths. -/
def packetFromSelector : RoutingISA.Code := .seq decodeLoop packetLoop

/-- A packet contributes its precise physical counts to the contiguous array and
leaves the canonical edge ordinals in scratch. All other memory words are preserved. -/
theorem packetFromSelector_run {w n d blocks K h : ℕ} (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w) (base src b s : ℕ)
    (select : Packet n d blocks → Selector n K h) (p : Packet n d blocks)
    (rsel : (r 43).val = (selectorOrder n K h (select p)).val)
    (radix : (r 44).val = Fintype.card (Edge (n+1)))
    (rb : (r 45).val = base) (rd : (r 46).val = n+1) (rs : (r 47).val = src)
    (rh : (r 48).val = h) (rwth : (r 49).val = s)
    (room : base+(n+1) ≤ 2^w) (scratch : src+h ≤ 2^w)
    (separate : src+h ≤ base ∨ base+(n+1) ≤ src)
    (fit : ∀ j < n+1, readings m (base+j) + h*s < 2^w) :
    BoundedRun pub macros packetFromSelector r m (15*h+7) (fun z =>
      (∀ j : Fin (n+1), z.mem (base+j) = readings m (base+j) + crossCount b s select (.inl p) j) ∧
      (∀ i : Fin h, z.mem (src+i) = (edgeOrder (n+1) ((select p).2 i)).val) ∧
      ∀ a, (a < base ∨ base+(n+1) ≤ a) → (a < src ∨ src+h ≤ a) → z.mem a = readings m a) := by
  let u := select p
  let E := Fintype.card (Edge (n+1))
  let raw := (selectorOrder n K h u).val
  have decode := decodeLoop_run pub macros r m src E h raw rsel radix rs rh Fintype.card_pos scratch
  rw [show 15*h+7 = (6*h+4)+(9*h+3) by omega]
  apply decode.seq
  intro t mt hd
  obtain ⟨hmem,keep⟩ := hd
  change readings mt = digitImage (readings m) src E raw h at hmem
  have decoded (k : Fin h) : readings mt (src+k) = (edgeOrder (n+1) (u.2 k)).val := by
    rw [hmem,digitImage,ite_eq_left (by have := k.isLt; omega),Nat.add_sub_cancel_left]
    exact selectorOrder_digit u k
  have untouched (a : ℕ) (ha : a < src ∨ src+h ≤ a) : readings mt a = readings m a := by
    rw [hmem,digitImage,ite_eq_right (by omega)]
  have rowOld (j : ℕ) (hj : j < n+1) : readings mt (base+j) = readings m (base+j) :=
    untouched _ (by omega)
  let dir k := (mt (src+k)).val % (n+1)
  have count := packetLoop_run pub macros t mt base (n+1) src h s
    ((keep 45 (by decide)).trans rb) ((keep 46 (by decide)).trans rd)
    ((keep 47 (by decide)).trans rs) ((keep 48 (by decide)).trans rh)
    ((keep 49 (by decide)).trans rwth) (Nat.succ_pos n) room scratch separate
    (fun j hj => (rowOld j hj).symm ▸ fit j hj)
  apply count.mono le_rfl
  intro z hz
  change z.mem = packetImage (readings mt) base s dir h at hz
  have directions (i : Fin h) : dir i = ((select p).2 i).2.val := by
    change readings mt (src+i) % (n+1) = _
    rw [decoded,edgeOrder_mod]
  have outside (a : ℕ) (ha : a < base ∨ base+(n+1) ≤ a) : z.mem a = readings mt a := by
    have no (k : ℕ) : a ≠ base+dir k := by have : dir k < n+1 := Nat.mod_lt _ (Nat.succ_pos n); omega
    simp [hz,packetImage,no]
  refine ⟨fun j => ?_, fun i => (outside (src+i) (by have := i.isLt; omega)).trans (decoded i),
    fun a ha hb => (outside a ha).trans (untouched a hb)⟩
  rw [hz,packetImage_crossCount b s base select p _ _ directions,rowOld _ j.isLt]

/-- The row update for a physical singleton reads its original ordered endpoints
and preserves the complement of the row array, including other singleton slots. -/
theorem singlePhysical_run {w n d blocks K h : ℕ} (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w) (base b s : ℕ)
    (select : Packet n d blocks → Selector n K h) (slot : SingleSlot n d blocks (h*b))
    (rb : (r 45).val = base) (rdim : (r 46).val = n+1) (rd : (r 47).val = d)
    (rx : (r 24).val = (finFunctionFinEquiv slot.1.val.1).val)
    (ry : (r 25).val = (finFunctionFinEquiv slot.1.val.2).val)
    (room : base+(n+1) ≤ 2^w)
    (fit : ∀ j : Fin (n+1), readings m (base+j) + crossCount b s select (.inr slot) j < 2^w) :
    BoundedRun pub macros singleLoop r m (13*(n+1)+5) (fun z =>
      (∀ j : Fin (n+1), z.mem (base+j) = readings m (base+j) + crossCount b s select (.inr slot) j) ∧
      ∀ a, a < base ∨ base+(n+1) ≤ a → z.mem a = readings m a) := by
  have pos : 0 < d := Nat.zero_lt_of_lt (slot.1.val.1 0).isLt
  have safe (j : ℕ) (hj : j < n+1) :
      readings m (base+j) + unequalDigit d (finFunctionFinEquiv slot.1.val.1)
        (finFunctionFinEquiv slot.1.val.2) j < 2^w := by
    have he := unequalDigit_crossCount b s select slot (⟨j,hj⟩ : Fin (n+1))
    rw [show j = (⟨j,hj⟩ : Fin (n+1)).val from rfl,he]
    exact fit ⟨j,hj⟩
  apply (singleLoop_run pub macros r m base (n+1) d _ _ rb rdim rd rx ry pos room safe).mono le_rfl
  intro z hz
  refine ⟨fun j => ?_,fun a ha => ?_⟩
  · rw [hz,singleImage_crossCount]
  · rw [hz,singleImage,ite_eq_right (by omega),Nat.add_zero]

end Cube.RowAccum

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterHostPins

/-! # Owned packet banks and the original padded host ends

A team needs only the bits at its own endpoint labels. The directed interval
table marks the beginning of the unused suffix of each ordered label pair.
Consequently checking those suffix words in the actual owner banks gives the
two zero factors of the physical host contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostAddress

open Crossing Physical NativeIntervals Tally VPVNP.MotifBase

variable {n d blocks b h K s : ℕ} {Team : Type*}

/-- Physical owner of the original endpoint, at the chosen grouping coordinate. -/
def endOwner (i : Fin (n+1)) (team : Fin d → Team) (dst : Bool)
    (u : Label (n+1) d × Label (n+1) d) : Team := team (if dst then u.2 i else u.1 i)

/-- The actual words supplied by the singleton and owned packet scatters at both endpoint labels. -/
structure EndBanks (i : Fin (n+1)) (team : Fin d → Team) (pack singles : Team → ℕ)
    (mem : Team → ℕ → ℕ) (single : SingleSlot n d blocks (h*b) → Bool)
    (ends : Packet n d blocks → Ends n → Fin (h*b) → Bool) (K s : ℕ) : Prop where
  /-- A retained singleton is available to each of its endpoint owners. -/
  singleton : ∀ (q : SingleSlot n d blocks (h*b)) (side : Bool),
    let t := endOwner i team side q.1.val
    mem t (singles t + (code q.1.val.1*d^(n+1)+code q.1.val.2)*(blocks*(h*b))+q.2.val) = (single q).toNat
  /-- A packet's demand bit is available in the group owning its attached cube vertex. -/
  demand : ∀ (p : Packet n d blocks) (v : Vertex n) (side : Bool) (j : Fin (h*b)),
    let t := team (vertexLabel p (if side then stop v else start v) i)
    mem t (pack t + Owned.packetIndex p*bankWidth n b h K s + demandOffset n b h K (v,side) j) =
      (ends p (v,side) j).toNat

/-- The public three-field directory and native arithmetic access the actual source bit of an original endpoint. -/
theorem EndBanks.read {i : Fin (n+1)} {team : Fin d → Team} {pack singles : Team → ℕ}
    {mem : Team → ℕ → ℕ} {single : SingleSlot n d blocks (h*b) → Bool}
    {ends : Packet n d blocks → Ends n → Fin (h*b) → Bool}
    (banks : EndBanks i team pack singles mem single ends K s)
    (u v : Label (n+1) d) (ord : Fin (blocks*(h*b))) (side : Bool) :
    let t := endOwner i team side (u,v)
    mem t (address d (n+1) blocks (h*b) (pack t) (bankWidth n b h K s) (selectorWidth n K h)
      (singles t) (code u) (code v) ord.val side) =
      (readEnd single ends side ((u,v),ord)).toNat := by
  intro t
  rw [address_eq_split,readEnd]
  cases hs : splitSlot n d blocks (h*b) ((u,v),ord) with
  | inr q =>
    have back := congrArg (splitSlot n d blocks (h*b)).symm hs
    rw [Equiv.symm_apply_apply] at back
    have hp : (u,v) = q.1.val := congrArg Prod.fst back
    simpa only [t,hp] using banks.singleton q side
  | inl z =>
    obtain ⟨p,v',j⟩ := z
    have back := congrArg (splitSlot n d blocks (h*b)).symm hs
    rw [Equiv.symm_apply_apply] at back
    have labels := (congrArg Prod.fst back).trans (inverseSlot_labels p v' j)
    change (u,v) = _ at labels
    have own : t = team (vertexLabel p (if side then stop v' else start v') i) := by
      change endOwner i team side (u,v) = _
      rw [labels]
      cases side <;> rfl
    rw [own]
    exact banks.demand p v' side j

/-- The native zero tests for all teams, on the actual shared-memory table of directed live widths. -/
def TailTests (i : Fin (n+1)) (team : Fin d → Team) (pack singles : Team → ℕ) (K s h b blocks : ℕ)
    (mem : Team → ℕ → ℕ) (used : ℕ → ℕ) : Prop :=
  ∀ t (u v : Label (n+1) d) (side : Bool), endOwner i team side (u,v) = t →
    ∀ j : Fin (blocks*(h*b)), used (code u*d^(n+1)+code v) ≤ j.val →
      mem t (address d (n+1) blocks (h*b) (pack t) (bankWidth n b h K s) (selectorWidth n K h)
        (singles t) (code u) (code v) j.val side) = 0

/-- Physical zero tests are exactly the host's two pins for every unoccupied padded slot.
The width readout is the result of the verified native interval pass. -/
theorem tailTests_iff {D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    {N : Network D P bits} {cell : N.Site → Cell} {l : NativeIntervals.Layout}
    {before dir : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin l.count}
    {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {hz : d^(n+1) = l.alphabet}
    (rows : PhysicalRows N cell l before ord row cells label (productCode n d l.alphabet hz))
    (image : l.Image before l.count dir) (cap)
    {i : Fin (n+1)} {team : Fin d → Team} {pack singles : Team → ℕ}
    {mem : Team → ℕ → ℕ} {single : SingleSlot n d blocks (h*b) → Bool}
    {ends : Packet n d blocks → Ends n → Fin (h*b) → Bool} (banks : EndBanks i team pack singles mem single ends K s) :
    TailTests i team pack singles K s h b blocks mem (fun k => dir (l.widths+k)) ↔
      ∀ q ∉ Set.range (packedSlotEmbedding N cell ord label blocks (h*b) cap),
        readEnd single ends false q = false ∧ readEnd single ends true q = false := by
  have missing (u v : Label (n+1) d) (j : Fin (blocks*(h*b))) :
      ((u,v),j) ∉ Set.range (packedSlotEmbedding N cell ord label blocks (h*b) cap) ↔
        dir (l.widths + (code u*d^(n+1)+code v)) ≤ j.val := by
    rw [mem_range_packedSlot_iff,not_lt,← rows.image_load image (u,v)]
    have he : pairCode (productCode n d l.alphabet hz) (u,v) = code u*d^(n+1)+code v := by
      change (finFunctionFinEquiv u).val*l.alphabet+(finFunctionFinEquiv v).val = _
      rw [← hz]
      rfl
    rw [he]
  constructor
  · intro tests q hq
    obtain ⟨⟨u,v⟩,j⟩ := q
    have both (side : Bool) : readEnd single ends side ((u,v),j) = false := by
      have hz := (banks.read u v j side).symm.trans (tests _ u v side rfl j ((missing u v j).mp hq))
      simpa using hz
    exact ⟨both false,both true⟩
  · intro pins t u v side own j hj
    subst t
    rw [banks.read]
    obtain ⟨src,dst⟩ := pins ((u,v),j) ((missing u v j).mpr hj)
    cases side <;> simp [src,dst]

end Cube.HostAddress

end BorderVNP
end Computability
end OAI

end
