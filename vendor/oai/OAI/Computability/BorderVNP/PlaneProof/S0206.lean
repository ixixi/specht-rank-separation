module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0193
public import OAI.Computability.BorderVNP.PlaneProof.S0043
public import OAI.Computability.BorderVNP.PlaneProof.S0154
public import OAI.Computability.BorderVNP.PlaneProof.S0197
public import OAI.Computability.BorderVNP.PlaneProof.S0198
public import OAI.Computability.BorderVNP.PlaneProof.S0172
public import OAI.Computability.BorderVNP.PlaneProof.S0196
public import OAI.Computability.BorderVNP.PlaneProof.S0103
public import OAI.Computability.QuantumFactoring.BitStackOptions
public import OAI.Computability.QuantumFactoring.BitStackNaturals
public import OAI.Computability.BorderVNP.PlaneProof.S0119
public import OAI.Computability.QuantumFactoring.BitStackListIndex
public import OAI.Computability.QuantumFactoring.BitStackMultiplier
public import Mathlib.Data.List.DropRight

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeHostScatterReadback

/-! # Reading back the bits scattered into each owned cell's exterior bank

The physical sparse order may interleave both ends of a cable with arbitrary unowned
or absorbed cables. Disjoint destination intervals ensure that each copied bit survives
all subsequent endpoints. All addresses outside the visited intervals retain their inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA.CompactWrite

/-- Distinct owned endpoints in the directory occupy disjoint half-open intervals. -/
def Layout.SeparateDestinations (l : Layout) (m : ℕ → ℕ) : Prop :=
  ∀ i < l.count, ∀ s, l.Owned m i s → ∀ k < l.count, ∀ t, l.Owned m k t →
    (i,s) ≠ (k,t) → Disjoint (l.dest m i s) (l.width m i) (l.dest m k t) (l.width m k)

/-- The actual owned endpoints to be placed among the cell bank's supplied words. -/
abbrev Layout.OwnedEnd (l : Layout) (m : ℕ → ℕ) :=
  {p : Fin l.count × Bool // l.Owned m p.1 p.2}

/-- The compact cell-bank layout gives disjoint destinations. Other supplied words may
share the same cell and occupy slots between the embedded crossing ends. -/
theorem Layout.separateDestinations_of_slabs {l : Layout} {m : ℕ → ℕ} {A : Type*}
    [Fintype A] {cells : ℕ} (cell : A → Fin cells) (row : A ↪ ℕ) (width : A → ℕ)
    (origin stride : ℕ) (room : ∀ c, Packing.Directory.DataSlabs.size cell width c ≤ stride)
    (ends : l.OwnedEnd m ↪ A)
    (widths : ∀ p, width (ends p) = l.width m p.val.1)
    (placed : ∀ p, l.dest m p.val.1 p.val.2 = origin + (cell (ends p)).val*stride +
      Packing.Directory.DataSlabs.base cell row width (ends p)) :
    l.SeparateDestinations m := by
  intro i hi s hs k hk t ht ne
  let p : l.OwnedEnd m := ⟨(⟨i,hi⟩,s),hs⟩
  let q : l.OwnedEnd m := ⟨(⟨k,hk⟩,t),ht⟩
  by_contra h
  change ¬(_ ≤ _ ∨ _ ≤ _) at h
  let a := max (l.dest m i s) (l.dest m k t)
  have pos := hs.1
  have pos' := ht.1
  have wp : a-l.dest m i s < width (ends p) := by
    rw [widths]; change a-l.dest m i s < l.width m i; dsimp [a]; omega
  have wq : a-l.dest m k t < width (ends q) := by
    rw [widths]; change a-l.dest m k t < l.width m k; dsimp [a]; omega
  let x : (v : A) × Fin (width v) := ⟨ends p,⟨a-l.dest m i s,wp⟩⟩
  let y : (v : A) × Fin (width v) := ⟨ends q,⟨a-l.dest m k t,wq⟩⟩
  have addr : Packing.Directory.DataSlabs.address cell row width origin stride x =
      Packing.Directory.DataSlabs.address cell row width origin stride y := by
    dsimp only [Packing.Directory.DataSlabs.address,x,y]
    rw [← placed p,← placed q]
    change l.dest m i s+(a-l.dest m i s) = l.dest m k t+(a-l.dest m k t)
    dsimp [a]; omega
  have equal := Packing.Directory.DataSlabs.address_injective cell row width origin stride room addr
  exact ne (congrArg (fun v : l.OwnedEnd m => (v.val.1.val,v.val.2))
    (ends.injective (congrArg Sigma.fst equal)))

variable {l : Layout} {before mem : ℕ → ℕ}

private theorem copyEnd_off {i a : ℕ} {side : Bool}
    (away : l.Owned before i side → a < l.dest before i side ∨ l.dest before i side+l.width before i ≤ a) :
    l.copyEnd before mem i side a = mem a := by
  apply ite_eq_right
  rintro ⟨owned,low,high⟩
  rcases away owned with h | h <;> omega

/-- Addresses outside all owned intervals of the first rows keep their input value.
This also covers the empty scan and a directory containing only absorbed cables. -/
theorem Layout.prefix_outside (l : Layout) (before : ℕ → ℕ) (n a : ℕ)
    (away : ∀ i < n, ∀ s, l.Owned before i s →
      a < l.dest before i s ∨ l.dest before i s + l.width before i ≤ a) :
    l.prefix before n a = before a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Layout.prefix,copyEnd_off (away n (Nat.lt_succ_self _) true),
      copyEnd_off (away n (Nat.lt_succ_self _) false)]
    exact ih fun i hi => away i (Nat.lt_succ_of_lt hi)

private theorem copyEnd_bit {i j : ℕ} {side : Bool} (owned : l.Owned before i side)
    (hj : j < l.width before i) :
    l.copyEnd before mem i side (l.dest before i side+j) = before (l.source before i side j) := by
  simp only [Layout.copyEnd,owned,Nat.le_add_right,Nat.add_lt_add_iff_left,hj,
    and_self,ite_true,Nat.add_sub_cancel_left]

private theorem copyEnd_other (apart : l.SeparateDestinations before) {i k j : ℕ} {s t : Bool}
    (hi : i < l.count) (hk : k < l.count) (owned : l.Owned before i s)
    (hj : j < l.width before i) (different : (i,s) ≠ (k,t)) :
    l.copyEnd before mem k t (l.dest before i s+j) = mem (l.dest before i s+j) := by
  apply copyEnd_off
  intro other
  rcases apart i hi s owned k hk t other different with h | h <;> omega

/-- After any prefix containing its row, each owned endpoint bit reads back exactly
the original singleton or antipodal packet bit chosen by its physical source address. -/
theorem Layout.prefix_owned_bit {l : Layout} {before : ℕ → ℕ}
    (apart : l.SeparateDestinations before) {i n : ℕ} (hin : i < n) (hn : n ≤ l.count)
    {s : Bool} (owned : l.Owned before i s) {j : ℕ} (hj : j < l.width before i) :
    l.prefix before n (l.dest before i s+j) = before (l.source before i s j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hi : i < l.count := hin.trans_le hn
    have hk : n < l.count := by omega
    rw [Layout.prefix]
    by_cases same : i = n
    · subst i
      cases s with
      | false =>
        rw [copyEnd_other apart hk hk owned hj (by simp : (n,false) ≠ (n,true))]
        exact copyEnd_bit owned hj
      | true => exact copyEnd_bit owned hj
    · rw [copyEnd_other apart hi hk owned hj (by simp [same] : (i,s) ≠ (n,true)),
        copyEnd_other apart hi hk owned hj (by simp [same] : (i,s) ≠ (n,false))]
      exact ih (by omega) (by omega)

/-- At the end of the directory, all owned source bits have arrived and every other
address retains the original word. -/
theorem Layout.prefix_readback (l : Layout) (before : ℕ → ℕ) (apart : l.SeparateDestinations before) :
    (∀ i < l.count, ∀ s, l.Owned before i s → ∀ j < l.width before i,
      l.prefix before l.count (l.dest before i s+j) = before (l.source before i s j)) ∧
    ∀ a, (∀ i < l.count, ∀ s, l.Owned before i s →
      a < l.dest before i s ∨ l.dest before i s+l.width before i ≤ a) →
      l.prefix before l.count a = before a :=
  ⟨fun _ hi _ owned _ hj => prefix_owned_bit apart hi le_rfl owned hj, prefix_outside l before l.count⟩

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketEncode

/-! # End-to-end native serialization of the sparse generator input

The complete counted word loop accepts any contiguous source interval. It preserves
all surrounding memory and protected registers and returns the exact encoded bit
length in its destination cursor. Its cost is linear in the source word count
times the physical word width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketEncode

open VPVNP.BurstRAM RationalHitting.StackLanguage Packing.Directory.ISA

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Physical source words, in the order in which the sparse generator parses them. -/
def Source (m : Memory w) (src : ℕ) (xs : List ℕ) : Prop :=
  ∀ i (hi : i < xs.length), readings m (src+i) = xs[i]

private theorem encoder_exact (e : Bool) (xs : List ℕ) (s : Bank w) (m : Memory w)
    (c : Constants (readings s)) (endReg : readings s 15 = readings s 14 + xs.length)
    (input : Source m (readings s 14) xs)
    (separate : CompactWrite.Disjoint (readings s 14) xs.length (readings s 20) (tags e (packet xs)).length)
    (fit : readings s 20 + (tags e (packet xs)).length < 2^w) :
    BoundedRun pub macros (encoder e) s m ((11*w+12)*xs.length+1)
      (Effect (.ofWords s m) xs.length (tags e (packet xs))) := by
  induction xs generalizing s m with
  | nil =>
    have guard : ¬ s 14 < s 15 := show ¬ readings s 14 < readings s 15 by simp [endReg]
    rw [show packet [] = [] by rfl, tags_nil]
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
    apply loop_done guard
    exact ⟨fun _ _ _ _ _ => rfl, (Nat.add_zero _).symm,
      (Nat.add_zero _).symm,rfl⟩
  | cons a xs ih =>
    let src := readings s 14
    let dst := readings s 20
    let part := recordBits e a
    let suffix := tags e (packet xs)
    have total := packet_chunk e a xs
    rw [total,List.length_append] at fit separate
    change dst+(part.length+suffix.length) < 2^w at fit
    have read : readings m src = a := by
      have h := input 0 (by simp)
      change readings m (src+0) = a at h
      simpa only [Nat.add_zero] using h
    have fitSrc : src+xs.length+1 < 2^w := by
      have h := (endReg.symm.trans_lt (s 15).isLt)
      simpa [src,List.length_cons,Nat.add_assoc] using h
    have hguard : s 14 < s 15 := show readings s 14 < readings s 15 by rw [endReg]; simp
    have word := record_run (pub := pub) (macros := macros) e s m a read c
      (by change src+1 < 2^w; omega) (by change dst+part.length < 2^w; omega)
    have ha : a.bits.length ≤ w := by
      rw [Nat.size_eq_bits_len]
      exact Nat.size_le.mpr (read ▸ (m src).isLt)
    apply (loop_step (f := (11*w+12)*xs.length+1) hguard word
      (Q := Effect (.ofWords s m) (1+xs.length) (part++suffix)) ?_).mono
    · rw [List.length_cons,Nat.mul_add,Nat.mul_one]; omega
    · intro z h
      simpa only [total,List.length_cons,Nat.add_comm 1,part,suffix] using h
    · intro t mt h
      have src' : readings t 14 = src+1 := h.source
      have dst' : readings t 20 = dst+part.length := h.destination
      have mem : readings mt = putDigits (readings m) dst part := h.memory
      have sep : src+(xs.length+1) ≤ dst ∨ dst+(part.length+suffix.length) ≤ src := separate
      have sep' : CompactWrite.Disjoint (readings t 14) xs.length (readings t 20) suffix.length := by
        unfold CompactWrite.Disjoint
        omega
      have input' : Source mt (readings t 14) xs := by
        intro i hi
        have bound : readings t 14+i < dst ∨ dst+part.length ≤ readings t 14+i := by omega
        have a' := input (i+1) (by simpa using hi)
        rw [mem,putDigits_outside _ _ _ _ bound,src']
        simpa [src,Nat.add_assoc,Nat.add_comm 1] using a'
      have end' : readings t 15 = readings t 14+xs.length := by
        have h15 := h.fixed 15 (by decide) (by decide) (by decide) (by decide)
        change readings t 15 = readings s 15 at h15
        rw [h15,endReg,src']
        simp [src,Nat.add_assoc,Nat.add_comm 1]
      apply (ih t mt (h.fixed.constants c) end' input' sep' (by change readings t 20+suffix.length < 2^w; omega)).mono le_rfl
      intro z g
      exact h.append g

/-- The physical RAM encodes every scalar once with one bit iteration per canonical
binary digit. The enclosing form can be concatenated across chunks before emitting
the enclosing terminator and external-wire suffix. -/
theorem encoder_run (e : Bool) (xs : List ℕ) (src dst : ℕ) (s : Bank w) (m : Memory w)
    (c : Constants (readings s)) (source : readings s 14 = src)
    (endReg : readings s 15 = src+xs.length) (destination : readings s 20 = dst)
    (input : Source m src xs)
    (separate : CompactWrite.Disjoint src xs.length dst (tags e (packet xs)).length)
    (fit : dst + (tags e (packet xs)).length < 2^w) :
    BoundedRun pub macros (encoder e) s m (40*(xs.length+1)*(w+1))
      (Effect (.ofWords s m) xs.length (tags e (packet xs))) := by
  subst src dst
  exact (encoder_exact e xs s m c endReg input separate fit).mono (by nlinarith) fun _ h => h

/-- The natural memory effect is the physical writer's consecutive word image,
using one machine word of value zero or one per scratch digit. -/
theorem putDigits_eq_putWords (m : Memory w) (dst : ℕ) (bs : List Bool) (hw : 0 < w) :
    putDigits (readings m) dst bs =
      readings (putWords m dst (bs.map fun b => DiagonalResidueRAM.word w b.toNat)) := by
  induction bs generalizing m dst with
  | nil => rfl
  | cons b bs ih =>
    simp only [putDigits,List.map_cons,putWords]
    have hb : b.toNat < 2^w := by
      have h := Nat.one_lt_two_pow hw.ne'
      cases b <;> simp_all
    have update : Function.update (readings m) dst b.toNat =
        readings (Function.update m dst (DiagonalResidueRAM.word w b.toNat)) := by
      funext i
      by_cases h : i = dst
      · subst i; simp [readings, DiagonalResidueRAM.word_val w _ hb]
      · simp [readings,h]
    rw [update,ih]

end RoutingISA.CellPacketEncode

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketCopyHeader

/-! # Native opaque-payload header decoder

The two output registers delimit precisely the payload whose length was encoded
in the preceding field. They can be passed directly to the bit-slice copier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketCopy

open VPVNP.BurstRAM CellPacketEncode

private def headerInit : Code := .seq (.copy 21 15) (.copy 22 0)
private def headerFinish : Code := .seq (.copy 14 15) (.binary .add 15 15 22)

/-- Parse a little-endian length field and replace its address pair by the payload address pair. -/
def header : Code := .seq headerInit (.seq (.whileLt 14 21 headerStep) headerFinish)

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Every address in the header is a physical Boolean-valued word. With the exclusive
payload end fitting the bank width, this fragment reads the length and installs both
payload cursors. It leaves the destination, protected frame registers and memory intact. -/
theorem headerRun (s : Bank w) (m : Memory w) (H n : ℕ) (c : Constants (readings s))
    (stop : readings s 15 = readings s 14 + H)
    (source : ∀ i : Fin H, readings m (readings s 14 + i.val) = (n.testBit i.val).toNat)
    (fitsHeader : n < 2^H) (fit : readings s 15 + n < 2^w) :
    BoundedRun pub macros header s m (10*H+6) (fun z =>
      (∀ j, j ≠ 14 → j ≠ 15 → j ≠ 16 → j ≠ 21 → j ≠ 22 → z.reg j = readings s j) ∧
      z.reg 14 = readings s 15 ∧ z.reg 15 = readings s 15 + n ∧ z.mem = readings m) := by
  obtain ⟨es,t,mt,init,cost,he⟩ := headerInit.runFixed pub macros s m ⟨trivial,trivial⟩
  have ht := congrArg NatState.reg he
  have hm := congrArg NatState.mem he
  change readings mt = readings m at hm
  have fixed (j : Reg) (a : j ≠ 21) (b : j ≠ 22) : readings t j = readings s j := by
    simpa [headerInit, Code.fixedEval, Code.evalNat, NatState.ofWords, a,b] using congrFun ht j
  have hsrc := fixed 14 (by decide) (by decide)
  have h21 : readings t 21 = readings s 15 := by
    simpa (config := {decide := true}) [headerInit, Code.fixedEval, Code.evalNat, NatState.ofWords] using congrFun ht 21
  have h22 : readings t 22 = 0 := by
    simpa (config := {decide := true}) [headerInit, Code.fixedEval, Code.evalNat, NatState.ofWords, c.1] using congrFun ht 22
  obtain ⟨fs,u,mu,loop,cost',regs,hu,mem⟩ := headerLoop_run (pub := pub) (macros := macros) t mt n H
    ((fixed 1 (by decide) (by decide)).trans c.2.1) (by rw [hsrc,h21,stop])
    (by rw [Nat.div_eq_of_lt fitsHeader,h22]) (by omega)
    (fun i => by rw [hm,hsrc]; exact source i)
  change readings u 22 = n at hu
  have hu15 : readings u 15 = readings s 15 := (regs 15 (by decide) (by decide) (by decide)).trans
    (fixed 15 (by decide) (by decide))
  have safe : headerFinish.fixedSafe w (readings pub) (.ofWords u mu) := by
    simpa (config := {decide := true}) [headerFinish, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly,
      Code.evalNat, addressOpFits, NatState.ofWords, hu15,hu] using fit
  obtain ⟨gs,z,mz,finish,cost'',hz⟩ := headerFinish.runFixed pub macros u mu safe
  have rz := congrArg NatState.reg hz
  refine ⟨_,z,mz,init.seq (loop.seq finish), ?_, fun j a b d e f => ?_, ?_, ?_, ?_⟩
  · rw [show traceCost (es ++ (fs ++ gs)) = traceCost es + traceCost (fs ++ gs) from VPVNP.RAMBuckets.cost_append ..,
      show traceCost (fs ++ gs) = traceCost fs + traceCost gs from VPVNP.RAMBuckets.cost_append ..]
    change traceCost es ≤ 2 at cost
    change traceCost gs ≤ 2 at cost''
    omega
  · have r : readings z j = readings u j := by
      simpa [headerFinish, Code.fixedEval, Code.evalNat, NatState.ofWords, a,b] using congrFun rz j
    exact (r.trans (regs j d e f)).trans (fixed j e f)
  · simpa (config := {decide := true}) [headerFinish, Code.fixedEval, Code.evalNat,
      NatState.ofWords, hu15] using congrFun rz 14
  · simpa (config := {decide := true}) [headerFinish, Code.fixedEval, Code.evalNat,
      NatState.ofWords, addressOp, hu15,hu] using congrFun rz 15
  · exact (congrArg NatState.mem hz).trans (mem.trans hm)

end RoutingISA.CellPacketCopy

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACompactBatchMemory

/-!
# Preservation of live data across a batch of compact cell writers

Earlier tasks can share read-only source words. They may reuse scratch storage once
a row is complete. Only future inputs, directory fields, and previously delivered
burst words must survive the writes that can still reach them.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactBatch

open VPVNP.BurstRAM Packing.Directory.ISA CellDispatch

/-- Both write intervals of the task are disjoint from the indicated protected span. -/
def Task.Apart (t : Task) (w start len : ℕ) : Prop :=
  CompactWrite.Disjoint start len t.scratch (12*t.external.length) ∧
    CompactWrite.Disjoint start len t.dest (CompactFrame.pack w t.payload).length

/-- A physical address inside a protected interval retains its previous word through both stores. -/
theorem Task.write_keeps {w start len : ℕ} (t : Task) (m : Memory w) (apart : t.Apart w start len)
    (a : ℕ) (lo : start ≤ a) (hi : a < start+len) : t.write m a = m a := by
  obtain ⟨pre,pack⟩ := apart
  unfold CompactWrite.Disjoint at pre pack
  rw [Task.write, putWords_outside _ _ _ _ (by omega), Task.seed, putWords_outside]
  simp only [List.length_map, CompactMachine.length_externalRecords]
  omega

/-- After any contiguous sequence of task executions disjoint from a given read address,
the value is exactly the word at the start of the sequence. -/
private theorem preserve {w : ℕ} (m : Memory w) (tasks : ℕ → Task) {start finish base len : ℕ}
    (range : start ≤ finish) (apart : ∀ j, start ≤ j → j < finish → (tasks j).Apart w base len)
    (a : ℕ) (lo : base ≤ a) (hi : a < base+len) :
    written m tasks finish a = written m tasks start a := by
  induction finish with
  | zero => have := Nat.eq_zero_of_le_zero range; subst start; rfl
  | succ k ih =>
    by_cases h : start = k+1
    · rw [h]
    · rw [written, (tasks k).write_keeps _ (apart k (by omega) (by omega)) a lo hi]
      exact ih (by omega) (fun j hj hk => apart j hj (by omega))

/-- The physically allocated batch table stays intact, future input words are retained
until their task starts, and completed compact bursts are preserved through later rows. -/
structure Allocation (w table count : ℕ) (tasks : ℕ → Task) : Prop where
  /-- The task pointer table is read-only during the scan. -/
  tableWords : ∀ i < count, (tasks i).Apart w table (5*count)
  /-- Future external bit arrays survive both write intervals of any earlier task. -/
  external : ∀ i j, i < j → j < count → (tasks i).Apart w (tasks j).extBase (tasks j).external.length
  /-- Future serialized program suffixes survive earlier writes. -/
  suffix : ∀ i j, i < j → j < count → (tasks i).Apart w
    ((tasks j).scratch+12*(tasks j).external.length) (tasks j).suffix.length
  /-- An earlier packed word burst cannot be overwritten by a later task. -/
  outputs : ∀ i j, i < j → j < count → (tasks j).Apart w (tasks i).dest
    (CompactFrame.pack w (tasks i).payload).length

/-- A statically stored, fitted batch layout supplies its live register and input
preconditions throughout the native scan. -/
theorem Allocation.ready {w table count : ℕ} {tasks : ℕ → Task} (a : Allocation w table count tasks)
    (m : Memory w) (init : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).Input m ∧ (tasks i).Fits w) :
    ∀ i < count, (tasks i).Stored (written m tasks i) table i ∧
      (tasks i).Input (written m tasks i) ∧ (tasks i).Fits w := by
  intro i hi
  obtain ⟨row,⟨input,body⟩,fit⟩ := init i hi
  have field (k : ℕ) (hk : k < 5) : written m tasks i (table+5*i+k) = m (table+5*i+k) :=
    preserve m tasks (start := 0) (Nat.zero_le i) (fun j _ hj => a.tableWords j (hj.trans hi)) _
      (by omega) (by omega)
  refine ⟨?_,⟨?_,?_⟩,fit⟩
  · unfold Task.Stored
    simp only [show written m tasks i (table+5*i) = m (table+5*i) from field 0 (by decide),
      field 1 (by decide), field 2 (by decide), field 3 (by decide), field 4 (by decide)]
    exact row
  · intro k hk
    rw [preserve m tasks (start := 0) (Nat.zero_le i) (fun j _ hj => a.external j i hj hi) _ (by omega) (by omega)]
    exact input k hk
  · intro k hk
    rw [preserve m tasks (start := 0) (Nat.zero_le i) (fun j _ hj => a.suffix j i hj hi) _ (by omega) (by omega)]
    exact body k hk

/-- The output burst of any completed task has exactly its canonical descriptor words,
even after all other tasks have finished. -/
theorem Allocation.result {w table count : ℕ} {tasks : ℕ → Task} (a : Allocation w table count tasks)
    (m : Memory w) (i : ℕ) (hi : i < count) :
    TeamRAM.previous (written m tasks count) (.burst (tasks i).dest (CompactFrame.pack w (tasks i).payload).length) =
      CompactFrame.pack w (tasks i).payload := by
  let xs := CompactFrame.pack w (tasks i).payload
  change List.ofFn (fun k : Fin xs.length => written m tasks count ((tasks i).dest+k.val)) = xs
  have val (k : Fin xs.length) : written m tasks count ((tasks i).dest+k.val) = xs[k] := by
    rw [preserve m tasks (start := i+1) hi (fun j hj hk => a.outputs i j (by omega) hk) _
      (Nat.le_add_right ..) (Nat.add_lt_add_left k.isLt _), written, Task.write]
    exact putWords_read ..
  simp_rw [val]
  exact List.ofFn_getElem ..

/-- Stores in the batch preserve the common frame and all three words of each public cell row. -/
theorem preserve_directory {w count : ℕ} {tasks : ℕ → Task} (m : Memory w) (pub : Arg → Word w)
    (frame : ∀ j < count, (tasks j).Apart w (pub 0).val 16)
    (rows : ∀ j < count, (tasks j).Apart w (Frame.ofMemory pub m).base (3*(Frame.ofMemory pub m).count)) :
    Frame.ofMemory pub (written m tasks count) = Frame.ofMemory pub m ∧
      ∀ i < (Frame.ofMemory pub m).count, ∀ k < 3,
        written m tasks count ((Frame.ofMemory pub m).address i+k) = m ((Frame.ofMemory pub m).address i+k) := by
  have field (k : ℕ) (hk : k < 16) : written m tasks count ((pub 0).val+k) = m ((pub 0).val+k) :=
    preserve m tasks (start := 0) (Nat.zero_le _) (fun j _ hj => frame j hj) _ (by omega) (by omega)
  constructor
  · simp only [Frame.ofMemory, show written m tasks count (pub 0).val = m (pub 0).val from field 0 (by decide),
      field 14 (by decide), field 15 (by decide)]
  · intro i hi k hk
    apply preserve m tasks (start := 0) (Nat.zero_le _) (fun j _ hj => rows j hj)
    all_goals unfold Frame.address; omega

/-- A physical row may refer to any task of its owner. After the batch its actual
call interval supplies exactly the external literal prefix followed by the compact suffix. -/
theorem Allocation.row_result {w table count : ℕ} {tasks : ℕ → Task} (a : Allocation w table count tasks)
    (m : Memory w) (pub : Arg → Word w)
    (frame : ∀ j < count, (tasks j).Apart w (pub 0).val 16)
    (rows : ∀ j < count, (tasks j).Apart w (Frame.ofMemory pub m).base (3*(Frame.ofMemory pub m).count))
    {i j : ℕ} (hi : i < (Frame.ofMemory pub m).count) (hj : j < count)
    (ptr : (m ((Frame.ofMemory pub m).address i+1)).val = (tasks j).dest)
    (len : (m ((Frame.ofMemory pub m).address i+2)).val = (CompactFrame.pack w (tasks j).payload).length) :
    TeamRAM.previous (written m tasks count) ((Frame.ofMemory pub (written m tasks count)).burst (written m tasks count) i) =
      CompactFrame.pack w (tasks j).payload := by
  obtain ⟨hf,hr⟩ := preserve_directory m pub frame rows
  rw [hf, Frame.burst, hr i hi 1 (by decide), hr i hi 2 (by decide), ptr, len]
  exact a.result m j hj

end RoutingISA.CompactBatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAExternalSeed

/-! # Native seed-prefix execution and memory image -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ExternalSeed

open VPVNP.BurstRAM DiagonalResidueRAM Packing.Directory.ISA CompactMachine

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- The physical prefix invariant, measured in processed boundary words. -/
structure At (initial : Bank w) (original : Memory w) (xs : List Bool) (src dst i : ℕ) (z : NatState) : Prop
    extends Frame initial src xs.length z where
  /-- Number of source bits already processed. -/
  index : z.reg 6 = i
  /-- Next free destination address. -/
  cursor : z.reg 20 = dst+12*i
  /-- Exact completed records, with the original memory everywhere else. -/
  memory : z.mem = readings (putWords original dst (recordPrefix w xs i))

/-- The next reverse source read is still the original word, even after the prefix stores. -/
theorem source_unchanged {initial s : Bank w} {m original : Memory w} {src dst i : ℕ}
    {xs : List Bool} (h : At initial original xs src dst i (.ofWords s m)) (hi : i < xs.length)
    (separate : CompactWrite.Disjoint src xs.length dst (12*xs.length)) :
    m (src+(xs.length-i-1)) = original (src+(xs.length-i-1)) := by
  apply Fin.ext
  have e := congrFun h.memory (src+(xs.length-i-1))
  change _ = (putWords original dst (recordPrefix w xs i) _).val at e
  rw [putWords_outside] at e
  · exact e
  · rw [length_prefix xs hi.le]
    rcases separate with left | right <;> omega

/-- One successful native iteration consumes one reverse input bit and appends its actual record. -/
theorem step_run {initial s : Bank w} {m original : Memory w} {src dst i : ℕ} {xs : List Bool}
    (h : At initial original xs src dst i (.ofWords s m)) (hi : i < xs.length)
    (separate : CompactWrite.Disjoint src xs.length dst (12*xs.length))
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+12*xs.length < 2^w)
    (value : (original (src+(xs.length-i-1))).val = xs[xs.length-i-1].toNat) :
    BoundedRun pub macros step s m step.slots (At initial original xs src dst (i+1)) := by
  let bit := xs[xs.length-i-1]
  let a := dst+12*i
  have live : (m (src+(xs.length-i-1))).val = bit.toNat := (source_unchanged h hi separate) ▸ value
  obtain ⟨es,t,readRun,cost,f,index,digit,cursor⟩ :=
    read_run (pub := pub) (macros := macros) bit h.toFrame hi h.index srcFit live
  have hw : 1 < 2^w := f.one.symm.trans_lt (t 1).isLt
  have regOne : t 1 = word w 1 := Fin.ext (f.one.trans (word_val w 1 hw).symm)
  have regZero : t 0 = word w 0 := Fin.ext (f.zero.trans (word_val w 0 (by omega)).symm)
  have address : t 20 = word w a := by
    rw [cursor]
    exact Fin.ext (h.cursor.trans (word_val w a (by dsimp [a]; omega)).symm)
  have fit : a+recordRegs.length < 2^w := by change dst+12*i+12 < 2^w; omega
  obtain ⟨fs,push,cost'⟩ := pushWords_runs pub macros recordRegs t m a address regOne fit (by decide)
  rw [recordRegs_map t bit regZero regOne digit] at push
  have mem : m = putWords original dst (recordPrefix w xs i) := funext fun j => Fin.ext (congrFun h.memory j)
  have updated : putWords m a ((literalRecord bit).map (fun b => word w b.toNat)) =
      putWords original dst (recordPrefix w xs (i+1)) := by
    rw [prefix_succ xs hi, putWords_append, length_prefix xs hi.le, ← mem]
  rw [updated] at push
  refine ⟨_,_,_,readRun.seq push,?_,?_⟩
  · rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append .., cost']
    change traceCost es + 25 ≤ read.slots + 25
    omega
  · have keep (j : Reg) (hj : j ≠ 20) : (Function.update t 20 (word w (a+recordRegs.length)) j).val =
        (t j).val := congrArg Fin.val (Function.update_of_ne hj ..)
    refine ⟨⟨(keep 0 (by decide)).trans f.zero, (keep 1 (by decide)).trans f.one,
      (keep 3 (by decide)).trans f.source, (keep 4 (by decide)).trans f.length,
      (keep 7 (by decide)).trans f.saved, fun j hj hn => (keep j hn).trans (f.keep j hj hn)⟩,
      (keep 6 (by decide)).trans index,?_,rfl⟩
    change (Function.update t 20 (word w (a+recordRegs.length)) 20).val = dst+12*(i+1)
    rw [Function.update_self, word_val _ _ fit]
    change dst+12*i+12 = dst+12*(i+1)
    omega

/-- The fixed entry routine initializes the scan from the caller's three argument registers. -/
theorem setup_run (s : Bank w) (m : Memory w) (xs : List Bool) {src dst : ℕ}
    (hw : 0 < w) (base : (s 3).val = src) (count : (s 4).val = xs.length)
    (dest : (s 5).val = dst) :
    BoundedRun pub macros setup s m setup.slots (At s m xs src dst 0) := by
  have one := Nat.one_lt_two_pow hw.ne'
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup, Code.block, Code.fixedSafe, Code.safeReadOnly, one]
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  constructor
  · constructor
    all_goals try simp (config := {decide := true}) [setup, Code.block, Code.fixedEval, Code.evalNat,
      NatState.ofWords, readings, base, count]
    intro r hr hn
    have ne (j : Reg) (hj : ¬ Preserved j) : r ≠ j := fun e => hj (e ▸ hr)
    simp [readings, Function.update_of_ne, hn, ne 0 (by unfold Preserved; decide), ne 1 (by unfold Preserved; decide),
      ne 6 (by unfold Preserved; decide), ne 7 (by unfold Preserved; decide)]
  · simp (config := {decide := true}) [setup, Code.block, Code.fixedEval, Code.evalNat]
  · simpa (config := {decide := true}) [setup, Code.block, Code.fixedEval, Code.evalNat, NatState.ofWords,
      readings] using dest
  · rfl

/-- The native writer emits the reverse-chronological external records and restores all
caller registers outside the six documented scratch registers. -/
theorem writer_runs (s : Bank w) (m : Memory w) (xs : List Bool) {src dst : ℕ}
    (hw : 0 < w) (base : (s 3).val = src) (count : (s 4).val = xs.length)
    (dest : (s 5).val = dst) (source : CompactWrite.Source m src xs)
    (separate : CompactWrite.Disjoint src xs.length dst (12*xs.length))
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+12*xs.length < 2^w) :
    ∃ es t, Runs pub macros writer s m es t
      (putWords m dst ((externalRecords xs).map (fun b => word w b.toNat))) ∧
      traceCost es ≤ setup.slots + (step.slots+1)*xs.length + 2 ∧
      ∀ r, Preserved r → t r = s r := by
  obtain ⟨es,u,mu,r,ct,h⟩ := setup_run (pub := pub) (macros := macros) s m xs hw base count dest
  let I := At s m xs src dst
  have loop := run_counted_loop pub macros 6 4 step xs.length step.slots I
    (fun _ _ f => ⟨f.index, f.length⟩)
    (fun i hi _ _ f => step_run f hi separate srcFit dstFit (source _ (by omega)))
    0 (Nat.zero_le _) u mu h
  obtain ⟨fs,t,mt,loop,cost,final⟩ := loop
  let result := Function.update t 20 (t 7)
  have last : Runs pub macros (.copy 20 7) t mt [tick w] result mt := Runs.localStep _ rfl rfl
  have image : mt = putWords m dst ((externalRecords xs).map (fun b => word w b.toNat)) := by
    have all : recordPrefix w xs xs.length = (externalRecords xs).map (fun b => word w b.toNat) := by
      simp [recordPrefix, externalRecords, List.take_of_length_le (show xs.reverse.length ≤ xs.length by simp)]
    apply funext; intro j; apply Fin.ext
    change (NatState.ofWords t mt).mem j = readings (putWords m dst _) j
    rw [← all]
    exact congrFun final.memory j
  rw [← image]
  refine ⟨_,result,r.seq (loop.seq last),?_,?_⟩
  · simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost es + (traceCost fs + 1) ≤ _
    rw [Nat.sub_zero, Nat.mul_comm xs.length] at cost
    omega
  · intro j hj
    by_cases he : j = 20
    · subst j
      exact (Function.update_self ..).trans (Fin.ext final.saved)
    · exact (Function.update_of_ne he ..).trans (Fin.ext (final.keep j hj he))

end RoutingISA.ExternalSeed

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATypedDirectory

/-!
# Product of private sparse-packet cell values at the assigned directory rows

Only the compact typed packet and the actual external bank travel on the burst.
All sparse-command translation and instruction expansion take place in the
finite private machine at slot zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactPacket

open CellMacro CellMacro.Generator CellSparse CellDispatch VPVNP.BurstRAM
open CompactMachine (CellInput)

/-- Stack work on the typed packet, after substituting the actual private translator time. -/
noncomputable def allowance (w d : ℕ) (c : CellInput) (translatorCost : ℕ) :=
  let D := c.directory
  let k := c.privateWires
  let e := c.external
  let ops := c.stmt.expand []
  3*((CompactFrame.pack w (Packet.input D k e)).length*w) +
    generationCost d (Packet.bits D k) e (D.program k) translatorCost + (2*(stream ops).length+1) + budget ops

/-- The explicit cost uses the typed metadata size, the actual translation time, the
unseeded generator costs, and the linear private sweep of the supplied external bits. -/
theorem allowance_eq (w d : ℕ) (c : CellInput) (t : ℕ) :
    let D := c.directory
    let k := c.privateWires
    let e := c.external
    let s := D.program k
    allowance w d c t =
      3*((CompactFrame.pack w (Packet.input D k e)).length*w) +
      (2*(7*(Packet.bits D k).length+10)+t+2) + scanCost (jobs (clocks d) d s []) +
      (2*(stream (s.expand [])).length+1) + budget (s.expand []) + 12*e.length := by
  dsimp only [allowance,generationCost,CellInput.stmt]
  obtain ⟨h,b⟩ := CompactMachine.byteCosts_withExternal c.external (c.directory.program c.privateWires) []
  rw [h,b]
  omega

/-- The concrete finite driver, actual directory bursts and clocked translated
program supply the packed private-machine witness on every owned row. -/
theorem packedRows {w d h n : ℕ} {f : Frame} {m : Memory w}
    (translate : Fragment IO) (cells : ℕ → CellInput) (hw : 0 < w)
    (span : ∀ i < f.count, (m (f.address i)).val = f.team →
      (m (f.address i+1)).val + (m (f.address i+2)).val ≤ 2^w)
    (cap : ∀ i < f.count, (m (f.address i)).val = f.team →
      (m (f.address i+2)).val ≤ TeamScales.width n (1/2))
    (words : ∀ i < f.count, (m (f.address i)).val = f.team →
      TeamRAM.previous m (f.burst m i) =
        CompactFrame.pack w (Packet.input (cells i).directory (cells i).privateWires (cells i).external))
    (depth : ∀ i < f.count, (m (f.address i)).val = f.team →
      ((cells i).directory.program (cells i).privateWires).FitsDepth d h)
    (translation : ∀ i < f.count, (m (f.address i)).val = f.team → ∃ t,
      translate.Runs t (io (Packet.bits (cells i).directory (cells i).privateWires) (cells i).external [])
        (io [] (cells i).external (serialized d ((cells i).directory.program (cells i).privateWires))) ∧
      2*allowance w d (cells i) t ≤ n^25) :
    CompactMachine.PackedRows f m (driver translate d h) n
      (fun i => Packet.input (cells i).directory (cells i).privateWires (cells i).external)
      (fun i => (cells i).stmt.expand []) := by
  refine ⟨hw,span,cap,words,?_⟩
  intro i hi own
  obtain ⟨t,trans,clock⟩ := translation i hi own
  obtain ⟨cost,bound,run⟩ := driver_run translate d h _ _ _ (depth i hi own) trans
  refine ⟨cost,run,?_⟩
  dsimp only [allowance] at clock
  omega

/-- A native directory accepting path over the typed-packet macro is fully determined
by the independent private choices at its owned rows. Summing their signs gives the
actual product of the cell contractions on the observed exterior bits. -/
theorem sum_typed_directory {w d h n : ℕ} {f : Frame} {m : Memory w} (pub : Arg → Word w)
    (translate : Fragment IO) (cells : ℕ → CellInput) (hw : 0 < w)
    (span : ∀ i < f.count, (m (f.address i)).val = f.team →
      (m (f.address i+1)).val + (m (f.address i+2)).val ≤ 2^w)
    (cap : ∀ i < f.count, (m (f.address i)).val = f.team →
      (m (f.address i+2)).val ≤ TeamScales.width n (1/2))
    (words : ∀ i < f.count, (m (f.address i)).val = f.team →
      TeamRAM.previous m (f.burst m i) =
        CompactFrame.pack w (Packet.input (cells i).directory (cells i).privateWires (cells i).external))
    (depth : ∀ i < f.count, (m (f.address i)).val = f.team →
      ((cells i).directory.program (cells i).privateWires).FitsDepth d h)
    (translation : ∀ i < f.count, (m (f.address i)).val = f.team → ∃ t,
      translate.Runs t (io (Packet.bits (cells i).directory (cells i).privateWires) (cells i).external [])
        (io [] (cells i).external (serialized d ((cells i).directory.program (cells i).privateWires))) ∧
      2*allowance w d (cells i) t ≤ n^25) :
    ∑ es ∈ f.histories pub m (CompactMachine.choices (driver translate d h) n),
        (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ((f.ownedRows m 0 f.count).map (fun i => (cells i).weight)).prod := by
  let payload (i : ℕ) := Packet.input (cells i).directory (cells i).privateWires (cells i).external
  let ops (i : ℕ) := (cells i).stmt.expand []
  have packed : CompactMachine.PackedRows f m (driver translate d h) n payload ops :=
    packedRows translate cells hw span cap words depth translation
  rw [CompactMachine.sum_directory pub _ n packed]
  congr 1
  apply List.map_congr_left
  intro i _
  exact CompactMachine.value_external_directory ..

end RoutingISA.CompactPacket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellFactorEmitFields

/-! # Typed factor fields for the one-copy private table printer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.FactorData

open ExactQuantumFactoring.BitStackProgram

private abbrev B := prodCode Typed.naturals Typed.booleans
private abbrev N := prodCode Typed.naturals Typed.naturals
private abbrev U := prodCode Nat.bits Typed.port

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → Factor}

/-- Four real binary-tag branches retrieve a payload field or return its caller-supplied
default. The computational branch is selected by the typed factor's actual constructor. -/
noncomputable def fold {ba bb : List ℕ × List Bool → β} {bc : List ℕ × List ℕ → β} {bd : ℕ × Port → β}
    (p : Procedure ea Typed.factor f)
    (a : Procedure B eb ba) (b : Procedure B eb bb) (c : Procedure N eb bc) (d : Procedure U eb bd) :
    Procedure ea eb (fun x => Sum.elim ba (Sum.elim bb (Sum.elim bc bd)) (Typed.factorFields (f x))) := by
  let z := (Procedure.casesSum a (Procedure.casesSum b (Procedure.casesSum c d))).precompose Typed.factorFields
  exact z.comp p

/-- Evaluate a truth table on the four constructor tags. -/
def tag (a b c d : Bool) : Factor → Bool
  | .truth .. => a
  | .sign .. => b
  | .gadget .. => c
  | .unary .. => d

/-- Compile a constructor-tag predicate. -/
noncomputable def tagP (a b c d : Bool) (p : Procedure ea Typed.factor f) :
    Procedure ea Procedure.boolCode (fun x => tag a b c d (f x)) :=
  (fold p (Procedure.constant B Procedure.boolCode a) (Procedure.constant B Procedure.boolCode b) (Procedure.constant N Procedure.boolCode c)
    (Procedure.constant U Procedure.boolCode d)).congrFun (fun x => by cases f x <;> rfl)

/-- Wire numbers in a one-copy truth, sign, or gadget table. -/
def wires : Factor → List ℕ
  | .truth ws _ | .sign ws _ | .gadget ws _ => ws
  | .unary .. => []

/-- Retrieve the literal list of wire offsets from the selected constructor. -/
noncomputable def wiresP (p : Procedure ea Typed.factor f) :
    Procedure ea Typed.naturals (fun x => wires (f x)) :=
  (fold p (Procedure.first ..) (Procedure.first ..) (Procedure.first ..) (Procedure.constant U Typed.naturals []))
    |>.congrFun (fun x => by cases f x <;> rfl)

/-- The Boolean rows of a truth or sign table. -/
def boolRows : Factor → List Bool
  | .truth _ bs | .sign _ bs => bs
  | _ => []

/-- Retrieve the Boolean table without converting any row to a field element. -/
noncomputable def boolRowsP (p : Procedure ea Typed.factor f) :
    Procedure ea Typed.booleans (fun x => boolRows (f x)) :=
  (fold p (Procedure.second ..) (Procedure.second ..) (Procedure.constant N Typed.booleans [])
    (Procedure.constant U Typed.booleans [])).congrFun (fun x => by cases f x <;> rfl)

/-- Natural-number identifiers of a gadget table. -/
def ids : Factor → List ℕ
  | .gadget _ is => is
  | _ => []

/-- Retrieve all gadget position identifiers in table order. -/
noncomputable def idsP (p : Procedure ea Typed.factor f) : Procedure ea Typed.naturals (fun x => ids (f x)) :=
  (fold p (Procedure.constant B Typed.naturals []) (Procedure.constant B Typed.naturals [])
    (Procedure.second ..) (Procedure.constant U Typed.naturals [])).congrFun (fun x => by cases f x <;> rfl)

/-- The unary wire offset and reported use-bit port. -/
def unaryFields : Factor → ℕ × Port
  | .unary n p => (n,p)
  | _ => (0,⟨0,0,0⟩)

/-- Retrieve the two fields of the unary-use constructor. -/
noncomputable def unaryP (p : Procedure ea Typed.factor f) : Procedure ea U (fun x => unaryFields (f x)) :=
  (fold p (Procedure.constant B U (0,⟨0,0,0⟩)) (Procedure.constant B U (0,⟨0,0,0⟩))
    (Procedure.constant N U (0,⟨0,0,0⟩)) (Procedure.identity U)).congrFun (fun x => by cases f x <;> rfl)

/-- Physically recompute a shifted literal port base and preserve its two encoded strides. -/
noncomputable def shiftPort {aux : α → ℕ} {p : α → Port}
    (ha : Procedure ea Nat.bits aux) (hp : Procedure ea Typed.port p) :
    Procedure ea Typed.port (fun x => (p x).shift (aux x)) := by
  let v := ProfileData.portFields.comp hp
  let first := (Procedure.first ..).comp v
  let rest := (Procedure.second ..).comp v
  exact ((Procedure.binaryAdd.comp (ha.pair first)).pair rest).result (fun _ => rfl)

end CellSparse.Packet.Emit.FactorData

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellEmitBoolean

/-! # Private construction of Boolean test fragments

Both the expression parameters and the number of temporary stack bits may be
computed from the packet. The resulting physical generator performs precisely
the sequence of reads and NAND instructions specified by `Term.emit`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
variable {f : β → α} {a b : α → Term} {v i : α → NatExpr}

/-- Change the typed input source while retaining the physical temporary depth. -/
noncomputable def preBool (p : Boolean ea a) (q : Procedure eb ea f) : Boolean eb (fun x => a (f x)) :=
  p.comp ((q.comp (Procedure.first eb Nat.bits)).pair (Procedure.second eb Nat.bits))

/-- Print a dynamic Boolean literal, independent of the number of temporary bits. -/
noncomputable def literalBool {b : α → Bool} (p : Procedure ea Procedure.boolCode b) :
    Boolean ea (fun x => .lit (b x)) :=
  (Procedure.ofBool id (fun bit => CellMacro.Generator.serialized 8 (.fixed (.literal bit)))).comp
    (p.comp (Procedure.first ea Nat.bits))

/-- Read a physical assignment bank bit below the current temporary stack. -/
noncomputable def wireBool (p : Address ea v) : Boolean ea (fun x => .wire (v x)) :=
  readStmt (addAddr (litAddr (Procedure.second ea Nat.bits)) (preAddr p (Procedure.first ea Nat.bits)))

/-- Compute one Boolean digit of a parameter from two dynamically generated addresses. -/
noncomputable def paramBool (p : Address ea v) (q : Address ea i) :
    Boolean ea (fun x => .paramBit (v x) (i x)) :=
  bitStmt (preAddr p (Procedure.first ea Nat.bits)) (preAddr q (Procedure.first ea Nat.bits))

/-- Emit a second operand after the first operand has pushed one value. -/
noncomputable def nextTemp (p : Boolean ea a) :
    Statement (prodCode ea Nat.bits) (fun x => (a x.1).emit (x.2+1)) :=
  p.comp ((Procedure.first ea Nat.bits).pair (Procedure.successor.comp (Procedure.second ea Nat.bits)))

/-- Private compiler for negation. -/
noncomputable def notBool (p : Boolean ea a) : Boolean ea (fun x => .not (a x)) :=
  seqStmt p (constStmt _ flip)

/-- Private compiler for conjunction, retaining the concrete stack offset of the right operand. -/
noncomputable def andBool (p : Boolean ea a) (q : Boolean ea b) :
    Boolean ea (fun x => .and (a x) (b x)) :=
  seqStmt p (seqStmt (nextTemp q) (seqStmt (constStmt _ (.fixed .nand)) (seqStmt (constStmt _ flip) (constStmt _ .nil))))

/-- Private compiler for disjunction. -/
noncomputable def orBool (p : Boolean ea a) (q : Boolean ea b) :
    Boolean ea (fun x => .or (a x) (b x)) :=
  seqStmt p (seqStmt (constStmt _ flip) (seqStmt (nextTemp q)
    (seqStmt (constStmt _ flip) (seqStmt (constStmt _ (.fixed .nand)) (constStmt _ .nil)))))

/-- Compile an arbitrary fixed Boolean formula at a dynamic scratch depth. -/
noncomputable def constBool (ea : α → List Bool) : (a : Term) → Boolean ea (fun _ => a)
  | .lit b => constStmt _ (.fixed (.literal b))
  | .wire w => wireBool (constAddr ea w)
  | .paramBit x k => paramBool (constAddr ea x) (constAddr ea k)
  | .not x => notBool (constBool ea x)
  | .and x y => andBool (constBool ea x) (constBool ea y)
  | .or x y => orBool (constBool ea x) (constBool ea y)

/-- Equality and implication reuse the exact source Boolean formulas. -/
noncomputable def equalBool (p : Boolean ea a) (q : Boolean ea b) :
    Boolean ea (fun x => (a x).equal (b x)) :=
  orBool (andBool p q) (andBool (notBool p) (notBool q))

/-- Emit a conditional guard test on the same assignment bank. -/
noncomputable def impliesBool (p : Boolean ea a) (q : Boolean ea b) :
    Boolean ea (fun x => (a x).implies (b x)) := orBool (notBool p) q

private noncomputable def startTerm (p : Boolean ea a) : Statement ea (fun x => (a x).emit 0) :=
  p.comp ((Procedure.identity ea).pair (Procedure.constant ea Nat.bits 0))

/-- Emit the complete Boolean test and consume its value with a guard. -/
noncomputable def guardBool (p : Boolean ea a) : Statement ea (fun x => (a x).guard) :=
  seqStmt (startTerm p) (constStmt _ (.fixed .guard))

/-- Emit the test and update the signed path parity with its value. -/
noncomputable def signBool (p : Boolean ea a) : Statement ea (fun x => (a x).sign) :=
  seqStmt (startTerm p) (constStmt _ (.fixed .sign))

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellEmitBoxCounts

/-! # Physical visit counts and global offsets for the sparse box printer

The source packet contains multiplicities in binary. Each resolved reference contributes
its multiplicity times the number of factors in one copy. Prefix sums use those binary
products directly and do not enumerate the corresponding repeated occurrences.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- Number of original factor occurrences at one resolved box descriptor. -/
noncomputable def blockMultiplicity : Procedure blockCode Nat.bits (fun b => b.copies * b.factors.length) :=
  Procedure.binaryMul.comp (blockCopies.pair ((Procedure.listLength Typed.factor (.truth [] [])).comp blockFactors))

private noncomputable def oneWeight :
    Procedure (prodCode emptyCode blockCode) Nat.bits
      (fun x : Unit × BoxBlock => x.2.copies*x.2.factors.length) :=
  blockMultiplicity.comp (Procedure.second emptyCode blockCode)

private noncomputable def weights : Procedure Typed.directory Typed.naturals
    (fun d => d.blocks.map fun b => b.copies*b.factors.length) :=
  (Procedure.listMapWith (f := fun (_ : Unit) (b : BoxBlock) => b.copies*b.factors.length)
    (⟨0,0,0,[]⟩ : BoxBlock) 0 oneWeight).comp
    ((Procedure.constant Typed.directory emptyCode ()).pair getBlocks)

private theorem fold_sum (xs : List ℕ) (n : ℕ) :
    xs.foldl (fun acc x => x+acc) n = xs.sum+n := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

private theorem sum_length (xs : List ℕ) (n : ℕ) :
    (xs.sum+n).bits.length ≤ (listCode Nat.bits xs).length+n.bits.length := by
  induction xs generalizing n with
  | nil => simp [listCode]
  | cons x xs ih =>
    have h := ih (x+n)
    have hx := bits_length_add x n
    rw [listCode_length_cons]
    simpa only [List.sum_cons, Nat.add_right_comm x xs.sum n, Nat.add_comm (x+n) xs.sum] using
      (show (xs.sum+(x+n)).bits.length ≤ 2*x.bits.length+2+(listCode Nat.bits xs).length+n.bits.length by omega)

private noncomputable def sumBinary : Procedure Typed.naturals Nat.bits List.sum := by
  let fold := Procedure.foldList 0 Procedure.binaryAdd Polynomial.X (by
    intro xs n i
    change ((xs.take i).foldl (fun acc x => x+acc) n).bits.length ≤ _
    rw [fold_sum,Polynomial.eval_X]
    exact (sum_length _ _).trans (Nat.add_le_add_right (listCode_length_take_le Nat.bits i xs) _))
  exact (fold.comp ((Procedure.identity Typed.naturals).pair (Procedure.constant _ Nat.bits 0))).congrFun
    (fun xs => by change xs.foldl _ 0 = _; rw [fold_sum,Nat.add_zero])

/-- The actual typed packet computes the total visit count without expanding any site copy. -/
noncomputable def getVisitCount : Procedure Typed.directory Nat.bits Directory.visitCount :=
  sumBinary.comp weights

private noncomputable def takeWeights : Procedure (prodCode Typed.naturals Nat.bits) Typed.naturals
    (fun x => x.1.take x.2) := by
  let xs := Procedure.first Typed.naturals Nat.bits
  let i := Procedure.second Typed.naturals Nat.bits
  let n := (Procedure.listLength Nat.bits 0).comp xs
  let left := Procedure.binarySub.comp (n.pair i)
  let rev := Procedure.listReverse Nat.bits 0
  let keep := (Procedure.listDrop Nat.bits).comp (left.pair (rev.comp xs))
  apply (rev.comp keep).congrFun
  rintro ⟨l,j⟩
  change (l.reverse.drop (l.length-j)).reverse = l.take j
  rw [← List.rdrop_eq_reverse_drop_reverse, List.rdrop]
  by_cases h : j ≤ l.length
  · rw [Nat.sub_sub_self h]
  · rw [Nat.sub_eq_zero_of_le (by omega : l.length ≤ j),Nat.sub_zero,
      List.take_length,List.take_of_length_le (by omega)]

/-- Original global row number of the first factor in the indexed box. The input box index
may exceed the number of descriptors, in which case the full prefix sum is returned. -/
noncomputable def getBlockStart : Procedure (prodCode Typed.directory Nat.bits) Nat.bits
    (fun x => ((x.1.blocks.take x.2).map (fun b => b.copies*b.factors.length)).sum) := by
  let w := weights.comp (Procedure.first Typed.directory Nat.bits)
  let i := Procedure.second Typed.directory Nat.bits
  exact (sumBinary.comp (takeWeights.comp (w.pair i))).congrFun (fun x => by
    change (((x.1.blocks.map _).take x.2).sum) = _
    rw [List.map_take])

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellEmitStatementCost

/-! # Sharp native printing clocks for compact control statements -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open CellMacro.Generator (serialized)

variable {α : Type} {ea : α → List Bool} {a b : α → NatExpr} {s t : α → Stmt}

/-- Printing a constant statement charges its actual sparse serialization. -/
theorem meter_constStmt (ea : α → List Bool) (s : Stmt) (x : α) :
    (constStmt ea s).meter x ≤ 3*((ea x).length+(serialized 8 s).length+1) :=
  meter_constWord ea _ x

/-- Sequential composition concatenates the actual two outputs. -/
theorem meter_seqStmt (p : Statement ea s) (q : Statement ea t) (x : α) :
    (seqStmt p q).meter x ≤ 10^12*(p.meter x+q.meter x) := by
  have he (z : α) : serialized 8 (s z) ++ serialized 8 (t z) = serialized 8 (.seq (s z) (t z)) := by
    simp [serialized,CellMacro.Generator.wire,records_append]
  change ((wordAppend p q).congrFun he).meter x ≤ _
  rw [Procedure.meter_congrFun (wordAppend p q) he x]
  exact meter_wordAppend p q x

/-- Read records have only constant framing overhead in addition to their address. -/
theorem meter_readStmt (p : Address ea a) (x : α) :
    (readStmt p).meter x ≤ 10^7*(addrMeter p x+1) := by
  have h := meter_singleRecord (wordPrepend [false,false,true] (p 8)) x
  have h₁ := meter_wordPrepend [false,false,true] (p 8) x
  have h₂ := meter_le_addrMeter p x (d:=8) (by decide)
  simp only [List.length_cons,List.length_nil] at h₁
  exact h.trans (by omega)

/-- Binary extraction prints its two address operands with linear overhead. -/
theorem meter_bitStmt (p : Address ea a) (q : Address ea b) (x : α) :
    (bitStmt p q).meter x ≤ 10^20*(addrMeter p x+addrMeter q x+1) := by
  let payload := wordAppend (framed (p 8)) (q 8)
  have h := meter_singleRecord (wordPrepend [false,true] payload) x
  have h₁ := meter_wordPrepend [false,true] payload x
  have h₂ := meter_wordAppend (framed (p 8)) (q 8) x
  have h₃ := meter_framed (p 8) x
  have h₄ := meter_le_addrMeter p x (d:=8) (by decide)
  have h₅ := meter_le_addrMeter q x (d:=8) (by decide)
  change payload.meter x ≤ _ at h₂
  simp only [List.length_cons,List.length_nil] at h₁
  exact h.trans (by omega)

/-- A dynamic loop prints its compact body just once. -/
theorem meter_loopStmt (p : Address ea a) (q : Statement ea s) (x : α) :
    (loopStmt p q).meter x ≤ 10^20*(addrMeter p x+q.meter x+1) := by
  let payload := wordAppend (framed (p 8)) q
  have h := meter_singleRecord (wordPrepend [true,false] payload) x
  have h₁ := meter_wordPrepend [true,false] payload x
  have h₂ := meter_wordAppend (framed (p 8)) q x
  have h₃ := meter_framed (p 8) x
  have h₄ := meter_le_addrMeter p x (d:=8) (by decide)
  change payload.meter x ≤ _ at h₂
  simp only [List.length_cons,List.length_nil] at h₁
  exact h.trans (by omega)

/-- Printing both alternatives, the difference address and their framing adds
only a fixed linear factor to the input-specific charges. -/
theorem meter_ifEqStmt (p : Address ea a) (q : Address ea b) (yes : Statement ea s)
    (no : Statement ea t) (x : α) :
    (ifEqStmt p q yes no).meter x ≤
      10^90*(addrMeter p x+addrMeter q x+yes.meter x+no.meter x+1) := by
  let delta := addAddr (subAddr p q) (subAddr q p)
  let arms := wordAppend (framed yes) no
  let payload := wordAppend (framed (delta 8)) arms
  have hd₀ := meter_addAddr (subAddr p q) (subAddr q p) x
  have hd₁ := meter_subAddr p q x
  have hd₂ := meter_subAddr q p x
  have h₀ := meter_le_addrMeter delta x (d:=8) (by decide)
  have h₁ := meter_framed (delta 8) x
  have h₂ := meter_framed yes x
  have h₃ := meter_wordAppend (framed yes) no x
  have h₄ := meter_wordAppend (framed (delta 8)) arms x
  have h₅ := meter_wordPrepend [true,true] payload x
  have h := meter_singleRecord (wordPrepend [true,true] payload) x
  change addrMeter delta x ≤ _ at hd₀
  simp only [List.length_cons,List.length_nil] at h₅
  change arms.meter x ≤ _ at h₃
  change payload.meter x ≤ _ at h₄
  exact h.trans (by omega)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end
