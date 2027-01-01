module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0188
public import OAI.Computability.BorderVNP.PlaneProof.S0206
public import OAI.Computability.BorderVNP.PlaneProof.S0189
public import OAI.Computability.BorderVNP.PlaneProof.S0163
public import OAI.Computability.BorderVNP.PlaneProof.S0198
public import OAI.Computability.BorderVNP.PlaneProof.S0084
public import OAI.Computability.BorderVNP.PlaneProof.S0110
public import OAI.Computability.QuantumFactoring.BitStackAdder
public import OAI.Computability.QuantumFactoring.BitStackBoundedUnary
public import OAI.Computability.QuantumFactoring.BitStackTestBit
public import OAI.Computability.BorderVNP.PlaneProof.S0207
public import OAI.Computability.BorderVNP.PlaneProof.S0011
public import OAI.Computability.BorderVNP.PlaneProof.S0180
public import OAI.Computability.BorderVNP.PlaneProof.S0181
public import OAI.Computability.BorderVNP.PlaneProof.S0114

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellPacketDispatch

/-! # Dispatch of sparse cell sources in the physical word machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellPacketEncode

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- A public word range is encoded in place. A private box length is decoded from
the actual received header before copying the opaque payload. -/
def dispatch : Code := .ifEq 10 0 (encoder true) (.seq CellPacketCopy.header (CellPacketCopy.copy true))

/-- The full native iteration first obtains its three-word descriptor. -/
def oneChunk : Code := .seq loadChunk dispatch

/-- Shared postcondition of the public encoder and private box reader. -/
def emitted (s : Bank w) (m : Memory w) (bits : List Bool) (z : NatState) : Prop :=
  Persistent (readings s) z.reg ∧ z.reg 2 = readings s 2 ∧
  z.reg 20 = readings s 20 + bits.length ∧ z.mem = putDigits (readings m) (readings s 20) bits

private theorem branch_run {s : Bank w} {m : Memory w} {x y : Reg} {a b : Code}
    {d : ℕ} {P : NatState → Prop}
    (run : BoundedRun pub macros (if s x = s y then a else b) s m d P) :
    BoundedRun pub macros (.ifEq x y a b) s m (1+d) P := by
  obtain ⟨es,t,mt,h,hr,hp⟩ := run
  exact ⟨_,t,mt,.ifEq h,Nat.add_le_add_left hr 1,hp⟩

private theorem header_persistent {r t : Reg → ℕ}
    (h : ∀ j, j≠14 → j≠15 → j≠16 → j≠21 → j≠22 → t j = r j) :
    Persistent r t := by
  intro i hi
  have small : i.val ≤ 9 ∨ i=18 := hi.imp And.left id
  apply h <;> intro he <;> subst i <;> norm_num at small

/-- Execute one selected encoder, deriving the source length of a private range
entirely from its RAM contents. -/
theorem dispatch_run (c : Chunk) (s : Bank w) (m : Memory w) (hc : Constants (readings s))
    (kind : readings s 10 = c.kind) (base : readings s 14 = c.base)
    (stop : readings s 15 = c.base + c.count) (input : c.Stored (readings m))
    (apart : c.endSource ≤ readings s 20) (fit : readings s 20 + (tags true c.bits).length < 2^w) :
    BoundedRun pub macros dispatch s m (c.work w) (emitted s m (tags true c.bits)) := by
  cases c with
  | words a xs =>
    have eq : s 10 = s 0 := Fin.ext (kind.trans hc.1.symm)
    have run := encoder_run (pub := pub) (macros := macros) true xs a (readings s 20) s m hc base stop rfl
      (fun i hi => input ⟨i,hi⟩) (.inl apart) fit
    unfold dispatch
    apply (branch_run (x := 10) (y := 0) (b := .seq CellPacketCopy.header (CellPacketCopy.copy true))
      (by simpa [eq] using run)).mono
    · simp only [Chunk.work]; nlinarith
    · intro z h
      exact ⟨persistent_of_fixed h.fixed, h.fixed 2 (by decide) (by decide) (by decide) (by decide),
        h.destination,h.memory⟩
  | box a H bs =>
    have neq : s 10 ≠ s 0 := fun he => Nat.one_ne_zero (kind.symm.trans ((congrArg Fin.val he).trans hc.1))
    have s14 : readings s 14 = a := base
    have s15 : readings s 15 = a+H := stop
    change readings s 20 + (tags true bs).length < 2^w at fit
    have endLe : a+H+bs.length ≤ readings s 20 := apart
    obtain ⟨fitHeader,head,body⟩ := input
    have run := CellPacketCopy.headerRun (pub := pub) (macros := macros) s m H bs.length hc
      (by rw [s14,s15]) (by simpa only [s14] using head) fitHeader
      (by have h := (s 20).isLt; change readings s 20 < 2^w at h; omega)
    have both := run.seq (Q := emitted s m (tags true bs)) (t := 7*bs.length+1) (b := CellPacketCopy.copy true)
      (fun t mt ⟨fix,t14,t15,mem⟩ => by
        change readings mt = readings m at mem
        change readings t 14 = readings s 15 at t14
        change readings t 15 = readings s 15 + bs.length at t15
        have per := header_persistent fix
        have t20 : readings t 20 = readings s 20 := fix 20 (by decide) (by decide) (by decide) (by decide) (by decide)
        have copy := CellPacketCopy.copy_run (pub := pub) (macros := macros) true t mt bs (per.constants hc)
          (by rw [t15,t14]) (by simpa only [mem,t14,s15] using body)
          (.inl (by simpa only [t14,s15,t20] using endLe)) (by simpa only [t20] using fit)
        apply copy.mono le_rfl
        rintro z ⟨fixed,_,dst,out⟩
        refine ⟨per.trans (persistent_of_fixed fixed),?_,?_,?_⟩
        · exact (fixed 2 (by decide) (by decide) (by decide) (by decide)).trans
            (fix 2 (by decide) (by decide) (by decide) (by decide) (by decide))
        · simpa only [t20] using dst
        · simpa only [mem,t20] using out)
    unfold dispatch
    apply (branch_run (x := 10) (y := 0) (a := encoder true) (by simpa [neq] using both)).mono
    · simp only [Chunk.work]; omega
    · exact fun _ h => h

/-- Actual RAM descriptor load and both data-source cases under one cost bound. -/
theorem oneChunk_run (c : Chunk) (s : Bank w) (m : Memory w) (a : ℕ)
    (cursor : readings s 2 = a) (hc : Constants (readings s)) (row : WordsAt (readings m) a c.descriptor)
    (input : c.Stored (readings m)) (endDesc : a+3 < 2^w) (apart : c.endSource ≤ readings s 20)
    (fit : readings s 20 + (tags true c.bits).length < 2^w) :
    BoundedRun pub macros oneChunk s m (7+c.work w) (fun z =>
      Persistent (readings s) z.reg ∧ z.reg 2 = a+3 ∧ z.reg 20 = readings s 20 + (tags true c.bits).length ∧
      z.mem = putDigits (readings m) (readings s 20) (tags true c.bits)) := by
  apply (loadChunk_run pub macros s m c a cursor hc row endDesc (apart.trans_lt (s 20).isLt)).seq
  rintro t mt ⟨per,cur,kind,src,stop,dst,mem⟩
  change readings t 20 = readings s 20 at dst
  change readings mt = readings m at mem
  apply (dispatch_run (pub := pub) (macros := macros) c t mt (per.constants hc) kind src stop
    (mem ▸ input) (dst ▸ apart) (dst ▸ fit)).mono le_rfl
  rintro z ⟨hp,hc,hd,hm⟩
  exact ⟨per.trans hp,hc.trans cur,by simpa only [dst] using hd,by simpa only [mem,dst] using hm⟩

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketFinishSuffix

/-! # Terminating the sparse descriptor and appending the external input bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellPacketEncode

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- After the final field marker, copy the separately addressed external bits verbatim. -/
def writeSuffix : Code := .seq CellPacketCopy.appendOne
  (.seq (.block [.copy 14 4, .binary .add 15 4 5]) (CellPacketCopy.copy false))

/-- Registers used by the enclosing cell dispatcher survive preparation of the external suffix. -/
def Controls (s t : Reg → ℕ) := ∀ i : Reg, i.val ≤ 9 → t i = s i

private theorem controls_of_fixed {s t : Reg → ℕ} (h : Fixed s t) : Controls s t := by
  intro i hi
  apply h <;> intro e <;> subst i <;> norm_num at hi

private theorem copy_setup (s : Bank w) (m : Memory w) (fit : readings s 4+readings s 5 < 2^w) :
    BoundedRun pub macros (.block [.copy 14 4, .binary .add 15 4 5]) s m 2 (fun z =>
      z.reg 14 = readings s 4 ∧ z.reg 15 = readings s 4+readings s 5 ∧
      (∀ j, j ≠ 14 → j ≠ 15 → z.reg j = readings s j) ∧ z.mem = readings m) := by
  let setup := Code.block [.copy 14 4, .binary .add 15 4 5]
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, NatState.ofWords, fit]
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [setup, Code.block, Code.fixedEval, Code.evalNat,
    addressOp, NatState.ofWords]
  intro j h14 h15
  simp [h14,h15]

/-- The source read is preserved across the terminator store. The native bit-copy loop
then leaves the enclosing marker and every external bit consecutively in shared memory. -/
theorem writeSuffix_run (s : Bank w) (m : Memory w) (ext : List Bool) (base cursor : ℕ)
    (c : Constants (readings s)) (sourceReg : readings s 4 = base)
    (lengthReg : readings s 5 = ext.length) (destReg : readings s 20 = cursor)
    (input : CompactWrite.Source m base ext)
    (apart : CompactWrite.Disjoint base ext.length cursor ([true]++ext).length)
    (srcFit : base+ext.length < 2^w) (dstFit : cursor+([true]++ext).length < 2^w) :
    BoundedRun pub macros writeSuffix s m (7*ext.length+5) (fun z =>
      Controls (readings s) z.reg ∧ z.reg 20 = cursor+([true]++ext).length ∧
      z.mem = putDigits (readings m) cursor ([true]++ext)) := by
  have length : ([true]++ext).length = 1+ext.length := by simp [Nat.add_comm]
  rw [length] at apart dstFit
  have init := CellPacketCopy.appendOne_run (pub := pub) (macros := macros) s m c (by omega)
  have run := init.seq (b := .seq (.block [.copy 14 4,.binary .add 15 4 5]) (CellPacketCopy.copy false))
    (t := 2+(7*ext.length+1)) (Q := fun z => Controls (readings s) z.reg ∧
      z.reg 20 = cursor+([true]++ext).length ∧ z.mem = putDigits (readings m) cursor ([true]++ext)) (by
      intro t mt h
      have base' : readings t 4 = base := (h.regs 4 (by decide)).trans sourceReg
      have len' : readings t 5 = ext.length := (h.regs 5 (by decide)).trans lengthReg
      have cur' : readings t 20 = cursor+1 := h.cursor.trans (congrArg (· + 1) destReg)
      have mem' : readings mt = putDigits (readings m) cursor [true] := by
        rw [← destReg]; exact h.mem
      have c' := h.effect.fixed.constants c
      apply (copy_setup (pub := pub) (macros := macros) t mt (by omega)).seq
        (b := CellPacketCopy.copy false) (t := 7*ext.length+1)
      rintro u mu ⟨h14,h15,regs,mem⟩
      have src : readings u 14 = base := h14.trans base'
      have cursor' : readings u 20 = cursor+1 := (regs 20 (by decide) (by decide)).trans cur'
      have stop : readings u 15 = readings u 14+ext.length := by
        change readings u 15 = readings t 4+readings t 5 at h15; omega
      have cu : Constants (readings u) :=
        ⟨(regs 0 (by decide) (by decide)).trans c'.1, (regs 1 (by decide) (by decide)).trans c'.2.1,
         (regs 18 (by decide) (by decide)).trans c'.2.2⟩
      have input' (i : Fin ext.length) : readings mu (readings u 14+i.val) = ext[i].toNat := by
        change readings mu = readings mt at mem
        rw [mem,mem',src,putDigits_outside]
        · exact input i i.isLt
        · have hi := i.isLt
          rcases apart with ha | ha <;> change _ < _ ∨ _ + 1 ≤ _ <;> omega
      have disj : readings u 14+ext.length ≤ readings u 20 ∨ readings u 20+ext.length ≤ readings u 14 := by
        rcases apart with ha | ha <;> omega
      apply (CellPacketCopy.copy_run (pub := pub) (macros := macros) false u mu ext cu stop input' disj
        (by change readings u 20+ext.length < 2^w; omega)).mono le_rfl
      rintro z ⟨fixed,_,dest,mz⟩
      constructor
      · intro i hi
        have n14 : i ≠ 14 := by intro eq; subst i; norm_num at hi
        have n15 : i ≠ 15 := by intro eq; subst i; norm_num at hi
        exact ((controls_of_fixed fixed i hi).trans (regs i n14 n15)).trans
          (controls_of_fixed h.effect.fixed i hi)
      constructor
      · change z.reg 20 = readings u 20+ext.length at dest
        rw [length]; omega
      · change z.mem = putDigits (readings mu) (readings u 20) ext at mz
        change readings mu = readings mt at mem
        rw [putDigits_append, ← mem', ← mem, show [true].length = 1 by rfl, ← cursor', mz])
  exact run.mono (by omega) fun _ h => h

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseExterior

/-! # Sparse external inputs for a private call on the dense sewn cell layout

A fragment names its logical position, physical RAM source and the contiguous
bits received there. The private decoder inserts zeros between fragments. The
report tail follows the supplied bank and is transported verbatim, so its last
count words remain available to the independent finite-field scalar read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open RationalHitting.StackLanguage VPVNP.BurstRAM

/-- A true interval of a cell's supplied bank. The native descriptor is exactly
the triple consisting of the relative logical start, physical source and width. -/
structure Span where
  /-- Relative index of the first logical bit. -/
  start : ℕ
  /-- Absolute RAM address at which the received interval begins. -/
  source : ℕ
  /-- The contiguous bit values at the source address. -/
  bits : List Bool
  deriving DecidableEq

/-- Exclusive dense logical endpoint. -/
def Span.stop (s : Span) := s.start+s.bits.length

/-- Three physical scalar words in the chronological source table. -/
def Span.words (s : Span) := [s.start,s.source,s.bits.length]

/-- The dense bank and its physical source agree on every listed bit. -/
def Span.Reads {w : ℕ} (s : Span) (m : Memory w) := CompactWrite.Source m s.source s.bits

/-- All intervals are ordered and disjoint and lie within the logical extent. -/
def Ordered (width : ℕ) : ℕ → List Span → Prop
  | pos,[] => pos ≤ width
  | pos,s::ss => pos ≤ s.start ∧ Ordered width s.stop ss

/-- The compact field uses one marker and two prefix-free words per live
interval. The final marker introduces the trailing zero length and raw report bits. -/
def encode (width : ℕ) (tail : List Bool) : ℕ → List Span → List Bool
  | pos,[] => false :: (codeWord (width-pos).bits ++ tail)
  | pos,s::ss => true :: (codeWord (s.start-pos).bits ++ codeWord s.bits ++ encode width tail s.stop ss)

/-- Private restoration of the supplied slots, in the unchanged logical slot order. -/
def expand (width : ℕ) (tail : List Bool) : ℕ → List Span → List Bool
  | pos,[] => List.replicate (width-pos) false ++ tail
  | pos,s::ss => List.replicate (s.start-pos) false ++ s.bits ++ expand width tail s.stop ss

/-- The zero-filled supplied interval has exactly the declared logical length. -/
theorem expand_length {width pos : ℕ} (tail : List Bool) (ss : List Span) (ordered : Ordered width pos ss) :
    pos+(expand width tail pos ss).length=width+tail.length := by
  induction ss generalizing pos with
  | nil => simp only [expand,List.length_append,List.length_replicate]; change pos ≤ width at ordered; omega
  | cons s ss ih =>
    have h := ih ordered.2
    simp only [expand,List.length_append,List.length_replicate,Span.stop] at h ⊢
    have := ordered.1
    omega

/-- Only addressed live bits, the true report tail and the word-sized interval
boundaries are read or written by the exterior serialization pass. -/
theorem encode_length {w width pos : ℕ} (tail : List Bool) (ss : List Span)
    (ordered : Ordered width pos ss) (fit : width < 2^w) :
    (encode width tail pos ss).length ≤ (2*w+4)*(ss.length+1)+2*(ss.map (fun s => s.bits.length)).sum+tail.length := by
  have finish (p : ℕ) (rows : List Span) (h : Ordered width p rows) : p ≤ width := by
    induction rows generalizing p with
    | nil => exact h
    | cons s ss ih => exact h.1.trans ((Nat.le_add_right ..).trans (ih _ h.2))
  have bitWidth (x : ℕ) (hx : x ≤ width) : x.bits.length ≤ w :=
    Nat.size_eq_bits_len x ▸ Nat.size_le.mpr (hx.trans_lt fit)
  induction ss generalizing pos with
  | nil =>
    have gap := bitWidth (width-pos) (Nat.sub_le ..)
    simp only [encode,List.length_cons,List.length_append,codeWord_length,List.length_nil,List.map_nil,List.sum_nil]
    omega
  | cons s ss ih =>
    have more := ih ordered.2
    have gap := bitWidth (s.start-pos) ((Nat.sub_le ..).trans ((Nat.le_add_right ..).trans (finish _ _ ordered.2)))
    simp only [encode,List.length_cons,List.length_append,codeWord_length,List.map_cons,List.sum_cons]
    rw [Nat.mul_succ]
    omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACompactBatchRow

/-! # Reading and executing one packed cell-preparation task -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactBatch

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM Packing.Directory.ISA

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Actual seed writes establish all payload bits in scratch memory and retain the suffix. -/
theorem Task.source_after_seed (t : Task) (m : Memory w) (hw : 0 < w) (input : t.Input m) :
    CompactWrite.Source (t.seed m) t.scratch t.payload := by
  intro j hj
  let bs := CompactMachine.externalRecords t.external
  let digits := bs.map (fun b => DiagonalResidueRAM.word w b.toNat)
  have len : digits.length = bs.length := List.length_map ..
  change j < (bs ++ t.suffix).length at hj
  change (putWords m t.scratch digits (t.scratch+j)).val = (bs++t.suffix)[j].toNat
  by_cases left : j < bs.length
  · let p : Fin digits.length := ⟨j,len ▸ left⟩
    have h := putWords_read m t.scratch digits p
    change putWords m t.scratch digits (t.scratch+j) = digits[j] at h
    rw [h, List.getElem_append_left left]
    simp only [digits, List.getElem_map]
    apply DiagonalResidueRAM.word_val
    have hh := Nat.one_lt_two_pow hw.ne'
    have hbit := (bs[j]).toNat_le
    omega
  · have le : bs.length ≤ j := by omega
    have pos : j-bs.length < t.suffix.length := by simp only [List.length_append] at hj; omega
    rw [putWords_outside m t.scratch (t.scratch+j) digits (Or.inr (by omega)), List.getElem_append_right le]
    have h := input.2 _ pos
    have hlen : bs.length = 12*t.external.length := CompactMachine.length_externalRecords _
    rwa [show t.scratch+12*t.external.length+(j-bs.length) = t.scratch+j by omega] at h

private theorem kept {table count i : ℕ} {s m es t mt} {c : Code} (r : Runs pub macros c s m es t mt)
    (h : Ready table count i s)
    (h39 : c.keeps 39 = true) (h2 : c.keeps 2 = true) (h32 : c.keeps 32 = true)
    (h33 : c.keeps 33 = true) (h34 : c.keeps 34 = true) (h35 : c.keeps 35 = true) :
    Ready table count i t := by
  simpa only [Ready,r.keepsReg h39,r.keepsReg h2,r.keepsReg h32,r.keepsReg h33,
    r.keepsReg h34,r.keepsReg h35] using h

private theorem fetch_run {table count i : ℕ} (a : Task) (s : Bank w) (m : Memory w)
    (ready : Ready table count i s) (row : a.Stored m table i)
    (fits : table+5*count ≤ 2^w) (hi : i < count) :
    ∃ es t, Runs pub macros fetch s m es t m ∧ traceCost es ≤ fetch.slots ∧ Ready table count i t ∧
      (t 3).val = a.extBase ∧ (t 4).val = a.external.length ∧ (t 5).val = a.scratch ∧
      (t 37).val = a.payload.length ∧ (t 38).val = a.dest := by
  have control := ready
  obtain ⟨one,_,base,_,ix,stride⟩ := control
  change readings s 39 = 1 at one
  change readings s 32 = table at base
  change readings s 34 = i at ix
  change readings s 35 = 5 at stride
  have safe : fetch.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [fetch, Code.block, Code.safeReadOnly, Code.evalNat,
      addressOpFits,addressOp,base,ix,stride,one]
    omega
  obtain ⟨es,t,r,c,eq⟩ := fetch.runReadOnly pub macros m s safe
  obtain ⟨h0,h1,h2,h3,h4⟩ := row
  refine ⟨es,t,r,c,kept r ready (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),?_⟩
  change readings t 3 = _ ∧ readings t 4 = _ ∧ readings t 5 = _ ∧ readings t 37 = _ ∧ readings t 38 = _
  rw [eq]
  simp (config := {decide := true}) [fetch, Code.block, Code.evalNat, addressOp,base,ix,stride,one]
  exact ⟨h0,h1,h2,h3,h4⟩

private theorem move_run (s : Bank w) (m : Memory w) :
    ∃ t, Runs pub macros move s m [tick w,tick w,tick w] t m ∧ t 3=s 5 ∧ t 4=s 37 ∧ t 5=s 38 := by
  let a := Function.update s 3 (s 5)
  let b := Function.update a 4 (a 37)
  let c := Function.update b 5 (b 38)
  have h : Runs pub macros (.copy 3 5) s m [tick w] a m := .localStep m rfl rfl
  have j : Runs pub macros (.copy 4 37) a m [tick w] b m := .localStep m rfl rfl
  have k : Runs pub macros (.copy 5 38) b m [tick w] c m := .localStep m rfl rfl
  exact ⟨_,h.seq (j.seq k),by simp (config := {decide := true}) [c,b,a]⟩

/-- The actual table read and two writers complete one task, preserve the high control
registers, and advance the loop cursor. The bound charges the seed and payload lengths separately. -/
theorem body_run {table count i : ℕ} (a : Task) (s : Bank w) (m : Memory w) (hw : 0 < w)
    (ready : Ready table count i s) (hi : i < count) (room : table+5*count ≤ 2^w)
    (row : a.Stored m table i) (input : a.Input m) (fit : a.Fits w) :
    ∃ es u, Runs pub macros body s m es u (a.write m) ∧ traceCost es ≤ a.cost ∧ Ready table count (i+1) u := by
  obtain ⟨xs,x,fr,fc,hx,x3,x4,x5,x37,x38⟩ := fetch_run (pub := pub) (macros := macros) a s m ready row room hi
  obtain ⟨ys,y,seed,sc,_⟩ := ExternalSeed.writer_runs (pub := pub) (macros := macros)
    x m a.external hw x3 x4 x5 input.1 fit.extSeparate fit.ext fit.prefixFit
  have hy : Ready table count i y :=
    kept seed hx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨z,mv,z3,z4,z5⟩ := move_run (pub := pub) (macros := macros) y (a.seed m)
  have hz := kept mv hy (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k (j : Reg) (hj : ExternalSeed.writer.keeps j = true) : y j = x j := seed.keepsReg hj
  have bs : (z 3).val = a.scratch := (congrArg Fin.val (z3.trans (k 5 (by decide)))).trans x5
  have bl : (z 4).val = a.payload.length := (congrArg Fin.val (z4.trans (k 37 (by decide)))).trans x37
  have bd : (z 5).val = a.dest := (congrArg Fin.val (z5.trans (k 38 (by decide)))).trans x38
  obtain ⟨zs,v,pack,pc⟩ := CompactWrite.writer_runs (pub := pub) (macros := macros) z (a.seed m)
    a.payload hw hz.2.1 bs bl bd (a.source_after_seed m hw input) fit.packSeparate fit.scratch fit.dest
  have hv := kept pack hz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let u := Function.update v 34 (BinaryOp.add.eval (v 34) (v 39))
  have inc : Runs pub macros (.binary .add 34 34 39) v (a.write m) [tick w] u (a.write m) := .localStep _ rfl rfl
  refine ⟨_,u,fr.seq (seed.seq (mv.seq (pack.seq inc))),?_,?_⟩
  · simp only [traceCost, VPVNP.RAMBuckets.cost_append] at *
    change _ + (_ + (3+(_+1))) ≤ a.cost
    unfold Task.cost
    change _ ≤ _ + 3 + _ + _ + 2 + 1
    omega
  · obtain ⟨one,width,base,size,index,stride⟩ := hv
    have bound := size.symm.trans_lt (v 33).isLt
    simp (config := {decide := true}) [Ready,u,BinaryOp.eval,Fin.val_add,one,width,base,size,index,
      stride,Nat.mod_eq_of_lt (by omega : i+1 < 2^w)]

end RoutingISA.CompactBatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPrefixEmit

/-! # Native descriptor emission for one-hot prefix checks

Every output is the compact serialization of the original bounded-loop command.
The symbolic row index and selector are supplied at their actual lexical depth.
The candidate loop stores one transition body for all possible prefix counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator

variable {α : Type} {ea : α → List Bool}

/-- Increment a native binary scalar while assembling the compact address tree. -/
noncomputable def prefixSucc {c : α → ℕ} (hc : Procedure ea Nat.bits c) :
    Procedure ea Nat.bits (fun x => c x+1) :=
  Procedure.binaryAdd.comp (hc.pair (Procedure.constant _ _ 1))

/-- Produce the physical row-major address expression of a single prefix flag. -/
noncomputable def prefixFlag {base cap : α → ℕ} {i k : α → NatExpr}
    (hb : Procedure ea Nat.bits base) (hc : Procedure ea Nat.bits cap) (hi : Address ea i) (hk : Address ea k) :
    Boolean ea (fun x => Prefix.flagTerm (base x) (cap x) (i x) (k x)) :=
  wireBool (addAddr (addAddr (litAddr hb) (mulAddr hi (litAddr (prefixSucc hc)))) hk)

/-- Serialize the bounded initialization loop for one flag rectangle. -/
noncomputable def prefixInit {base cap : α → ℕ} (hb : Procedure ea Nat.bits base) (hc : Procedure ea Nat.bits cap) :
    Statement ea (fun x => Prefix.initGen (base x) (cap x)) := by
  let k := constAddr ea (.index 0)
  let z := constAddr ea (.lit 0)
  let flag := prefixFlag hb hc z k
  exact loopStmt (litAddr (prefixSucc hc)) (ifEqStmt k z (guardBool flag) (guardBool (notBool flag)))

/-- Emit the exact NAND implementation of a transition, with the previous flag
supplied by the zero or positive candidate branch. -/
noncomputable def prefixTest {base cap : α → ℕ} {i k : α → NatExpr} {m prior : α → Term}
    (hb : Procedure ea Nat.bits base) (hc : Procedure ea Nat.bits cap)
    (hi : Address ea i) (hk : Address ea k) (hm : Boolean ea m) (hp : Boolean ea prior) :
    Boolean ea (fun x => Prefix.rowTest (base x) (cap x) (i x) (k x) (m x) (prior x)) :=
  equalBool (prefixFlag hb hc (addAddr hi (constAddr ea (.lit 1))) hk)
    (orBool (andBool (notBool hm) (prefixFlag hb hc hi hk)) (andBool hm hp))

/-- Emit the two candidate branches and their common loop. Caller-supplied
addresses and match terms are embedded under this candidate counter. -/
noncomputable def prefixStep {base cap : α → ℕ} {i : α → NatExpr} {m : α → Term}
    (hb : Procedure ea Nat.bits base) (hc : Procedure ea Nat.bits cap)
    (hi : Address ea (fun x => (i x).weaken)) (hm : Boolean ea (fun x => (m x).weaken)) :
    Statement ea (fun x => Prefix.stepGen (base x) (cap x) (i x) (m x)) := by
  let k := constAddr ea (.index 0)
  let z := constAddr ea (.lit 0)
  let pred := prefixFlag hb hc hi (subAddr k (constAddr ea (.lit 1)))
  let zero := guardBool (prefixTest hb hc hi k hm (constBool ea (.lit false)))
  let positive := guardBool (prefixTest hb hc hi k hm pred)
  exact loopStmt (litAddr (prefixSucc hc)) (ifEqStmt k z zero positive)

/-- Serialize the full copy loop and candidate loop without expanding either trip count. -/
noncomputable def prefixGenerator {base copies cap : α → ℕ} {m : α → NatExpr → Term}
    (hb : Procedure ea Nat.bits base) (hj : Procedure ea Nat.bits copies) (hc : Procedure ea Nat.bits cap)
    (hm : Boolean ea (fun x => (m x (.index 0)).weaken)) :
    Statement ea (fun x => Prefix.generator (base x) (copies x) (cap x) (m x)) :=
  seqStmt (prefixInit hb hc) (loopStmt (litAddr hj)
    (prefixStep (i := fun _ => .index 0) hb hc (constAddr ea (.index 1)) hm))

/-- Locally allocated flags use two bounded-loop descriptors irrespective of their number. -/
noncomputable def scopedFlags {n : α → ℕ} {s : α → Stmt} (hn : Procedure ea Nat.bits n) (hs : Statement ea s) :
    Statement ea (fun x => localFlags (n x) (s x)) :=
  seqStmt (loopStmt (litAddr hn) (constStmt ea (.fixed .guess))) (seqStmt hs (loopStmt (litAddr hn)
    (constStmt ea (.seq (.fixed (.literal false)) (.seq (.fixed .nand) (.fixed .guard))))))

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellProfileWordEmit

/-! # Uniform serialization of a little-endian selector equality

The public label has a canonical binary encoding. Reading its digit first clips
the index to the length of this encoding. The terminal test reads the bit length
of the whole label, so an out-of-width label fails the same high-bit check as
the source compiler.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open ExactQuantumFactoring.BitStackProgram.Procedure (boolCode)

/-- Count the digits in the canonical binary encoding. -/
noncomputable def digitCount : Procedure Nat.bits unaryCode Nat.size :=
  (Procedure.length.precompose Nat.bits).congrFun Nat.size_eq_bits_len

/-- Read a binary digit after clipping the index to the encoded length. -/
noncomputable def binaryDigit : Procedure (prodCode Nat.bits Nat.bits) boolCode
    (fun x => x.1.testBit x.2) := by
  let j := Procedure.first Nat.bits Nat.bits
  let i := Procedure.second Nat.bits Nat.bits
  let k := Procedure.clippedUnary.comp ((digitCount.comp j).pair i)
  refine (Procedure.testBit.comp (j.pair k)).congrFun ?_
  intro x
  change x.1.testBit (min x.1.size x.2) = x.1.testBit x.2
  by_cases hi : x.2 ≤ x.1.size
  · rw [min_eq_right hi]
  · rw [min_eq_left (by omega), Nat.testBit_lt_two_pow (Nat.size_le.mp (le_refl _)),
      Nat.testBit_lt_two_pow (Nat.size_le.mp (by omega))]

variable {α : Type} {ea : α → List Bool}

/-- Read the public digit at the current lane of the operand pass. -/
noncomputable def wordDigitFor {j : α → ℕ} (hj : Procedure ea Nat.bits j) :
    Procedure (prodCode ea Nat.bits) boolCode (fun x => (j x.1).testBit x.2) :=
  binaryDigit.comp ((hj.comp (Procedure.first ea Nat.bits)).pair (Procedure.second ea Nat.bits))

/-- Check the remaining high digits in one call after the operand pass. -/
noncomputable def wordTerminal {n j : α → ℕ} (hn : Procedure ea unaryCode n) (hj : Procedure ea Nat.bits j) :
    Procedure ea boolCode (fun x => decide ((j x).size ≤ n x)) :=
  Procedure.unaryLe.comp ((digitCount.comp hj).pair hn)

/-- Emit one wire comparison at the supplied temporary depth. -/
noncomputable def wordLaneTest {j : α → ℕ} {a : α → ℕ → NatExpr}
    (hj : Procedure ea Nat.bits j) (ha : Address (prodCode ea Nat.bits) (fun z => a z.1 z.2)) :
    Boolean (prodCode ea Nat.bits) (fun x => (Term.wire (a x.1 x.2)).equal (.lit ((j x.1).testBit x.2))) :=
  equalBool (wireBool ha) (literalBool (wordDigitFor hj))

/-- Print the word equality for a unary width, with a binary label and one
address supplied per original lane. -/
noncomputable def wordIsRange {n j : α → ℕ} {a : α → ℕ → NatExpr}
    (hn : Procedure ea unaryCode n) (hj : Procedure ea Nat.bits j)
    (ha : Address (prodCode ea Nat.bits) (fun z => a z.1 z.2)) :
    Boolean ea (fun x => wordIs ((List.range (n x)).map (a x)) (j x)) := by
  let code := foldRange (t := fun (x : α) i => (Term.wire (a x i)).equal (.lit ((j x).testBit i)))
    false hn (wordTerminal hn hj) (wordLaneTest hj ha)
  exact code.congrFun (fun x => congrArg (fun t : Term => CellMacro.Generator.serialized 8 (t.emit x.2))
    (TermFold.wordIs_range (n x.1) (j x.1) (a x.1)).symm)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellBoxMapMeter

/-! # Metering compact reference lookup on the true input and output table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B T I : Type} {ea : A → List Bool} {eb : B → List Bool}
variable {et : T → List Bool} {f : A → B → T}

/-- Mapping compact references costs at most one degree more than the indexed
lookup. The state that stores output prefixes is charged at their true word lengths. -/
theorem measured_listMapWith (d : B) (e : T)
    (p : Procedure (prodCode ea eb) et (fun y => f y.1 y.2))
    (arg : I → A × List B) (s : I → ℕ) {K H : ℕ}
    (hsize : ∀ i, (prodCode ea (listCode eb) (arg i)).length +
      (listCode et ((arg i).2.map (f (arg i).1))).length + 1 ≤ H*(s i+1))
    (hchild : ∀ i, ∀ b ∈ (arg i).2, p.cost ((arg i).1,b) ≤ K*(s i+1)^9) :
    Measured s 10 (listMapWith d e p) arg := by
  obtain ⟨Q,hQ⟩ := cost_listMapWith (ea:=ea) (eb:=eb) et d e
  let R := 3*(H+1)+(H+1)^2
  refine ⟨Q*(H+1)*(K+H^9+R^2+1)+H,fun i => ?_⟩
  let x := arg i
  let t := s i+1
  let a := (prodCode ea (listCode eb) x).length
  let z := (listCode et (x.2.map (f x.1))).length
  let n := x.2.length
  have ht : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
  have hs : a+z+1 ≤ H*t := hsize i
  have hn : n ≤ a := by
    have := list_length_le_code eb x.2
    simp only [n,a,prodCode,pairBits_length]
    omega
  have hz (b : B) (hb : b ∈ x.2) : (et (f x.1 b)).length ≤ z :=
    code_le_of_mem et (List.mem_map_of_mem hb)
  have hcost := hQ p x hz (hchild i)
  have hn' : n+1 ≤ (H+1)*t := by rw [Nat.add_mul,Nat.one_mul]; omega
  have hz' : z+1 ≤ (H+1)*t := by rw [Nat.add_mul,Nat.one_mul]; omega
  have h₁ : a+1 ≤ H*t := by omega
  have ha := Nat.pow_le_pow_left h₁ 9
  rw [Nat.mul_pow] at ha
  have h₂ : t ≤ t^2 := by simpa only [pow_one] using Nat.pow_le_pow_right ht (show 1 ≤ 2 by decide)
  have h₃ : (H+1)*t ≤ (H+1)*t^2 := Nat.mul_le_mul_left _ h₂
  have hprod := Nat.mul_le_mul hn' hz'
  rw [show ((H+1)*t)*((H+1)*t)=(H+1)^2*t^2 by ring] at hprod
  have hspan : tabSpan (prodCode ea (listCode eb)) n x z ≤ R*t^2 := by
    change a+n+(n+1)*(z+1)+1 ≤ (3*(H+1)+(H+1)^2)*t^2
    rw [Nat.add_mul (3*(H+1)) ((H+1)^2),Nat.mul_assoc 3 (H+1)]
    have hR : H*t ≤ (H+1)*t := Nat.mul_le_mul_right t (by omega)
    omega
  have hsp := Nat.pow_le_pow_left hspan 2
  rw [Nat.mul_pow,← pow_mul] at hsp
  have h₄ : t^(2*2) ≤ t^9 := Nat.pow_le_pow_right ht (by decide)
  have hsp' := hsp.trans (Nat.mul_le_mul_left _ h₄)
  have ht' : 1 ≤ t^9 := Nat.one_le_pow _ _ ht
  have hv : K*t^9+(a+1)^9+(tabSpan (prodCode ea (listCode eb)) n x z)^2+1 ≤
      (K+H^9+R^2+1)*t^9 := by
    simp only [Nat.add_mul,Nat.one_mul]
    omega
  have hfin := hcost.trans (Nat.mul_le_mul (Nat.mul_le_mul_left Q hn') hv)
  change _ ≤ Q*((H+1)*t)*((K+H^9+R^2+1)*t^9) at hfin
  rw [show Q*((H+1)*t)*((K+H^9+R^2+1)*t^9)=Q*(H+1)*(K+H^9+R^2+1)*t^10 by ring] at hfin
  change (listMapWith d e p).cost x+a+z+1 ≤ (Q*(H+1)*(K+H^9+R^2+1)+H)*t^10
  rw [Nat.add_mul]
  have ht₁ : t ≤ t^10 := by simpa only [pow_one] using Nat.pow_le_pow_right ht (show 1 ≤ 10 by decide)
  have hw := hs.trans (Nat.mul_le_mul_left H ht₁)
  omega

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  measured_listMapWith)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellBoxPrimitiveMeter

/-! # Actual charges for binary arithmetic on resolved block sizes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0206 (takeWeights sumBinary)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

private theorem sizeBits_le (i : ℕ) : i.bits.length ≤ i := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

/-- The product routine reads the multiplicity and the length of the one-copy table.
Every intermediate binary field has size linear in that compact block. -/
theorem measured_blockMultiplicity :
    Procedure.Measured (fun b => (blockCode b).length) 9 blockMultiplicity id := by
  unfold blockMultiplicity
  apply Procedure.Measured.comp
  · apply Procedure.Measured.pair
    · exact Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1) (by simp)
    · apply Procedure.Measured.comp
      · exact Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1) (by simp)
      · apply Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1)
        intro b
        simp only [blockCode,id_eq,prodCode,pairBits_length,Nat.one_mul]
        omega
  · apply Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1)
    intro b
    have h := (sizeBits_le b.factors.length).trans (list_length_le_code Typed.factor b.factors)
    simp only [blockCode,id_eq,prodCode,pairBits_length,Nat.one_mul,Function.comp_apply]
    omega

/-- The prefix routine reverses a list, drops the suffix, and reverses the result.
Its physical intermediate words are bounded by the original list and binary index. -/
theorem measured_takeWeights :
    Procedure.Measured (fun x => (prodCode Typed.naturals Nat.bits x).length) 9 takeWeights id := by
  let e := prodCode Typed.naturals Nat.bits
  let xs := Procedure.first Typed.naturals Nat.bits
  let i := Procedure.second Typed.naturals Nat.bits
  let n := (Procedure.listLength Nat.bits 0).comp xs
  let left := Procedure.binarySub.comp (n.pair i)
  let rev := Procedure.listReverse Nat.bits 0
  let keep := (Procedure.listDrop Nat.bits).comp (left.pair (rev.comp xs))
  have hx : Procedure.Measured (fun x => (e x).length) 9 xs id :=
    Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1) (by simp [e])
  have hi : Procedure.Measured (fun x => (e x).length) 9 i id :=
    Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1) (by simp [e])
  have hn : Procedure.Measured (fun x => (e x).length) 9 n id := by
    apply Procedure.Measured.comp _ _ _ hx
    apply Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1)
    rintro ⟨l,j⟩
    simp [e,prodCode,pairBits_length,Typed.naturals]
    omega
  have hl : Procedure.Measured (fun x => (e x).length) 9 left id := by
    apply Procedure.Measured.comp _ _ _ (Procedure.Measured.pair _ _ _ hn hi)
    apply Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1)
    rintro ⟨l,j⟩
    have := (sizeBits_le l.length).trans (list_length_le_code Nat.bits l)
    simp only [e,prodCode,pairBits_length,Typed.naturals,id_eq,Function.comp_apply,Nat.one_mul]
    omega
  have hr : Procedure.Measured (fun x => (e x).length) 9 (rev.comp xs) id := by
    apply Procedure.Measured.comp _ _ _ hx
    apply Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1)
    rintro ⟨l,j⟩
    simp only [e,prodCode,pairBits_length,Typed.naturals,id_eq,Nat.one_mul]
    omega
  have hk : Procedure.Measured (fun x => (e x).length) 9 keep id := by
    apply Procedure.Measured.comp _ _ _ (Procedure.Measured.pair _ _ _ hl hr)
    apply Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 2)
    rintro ⟨l,j⟩
    have := (sizeBits_le (l.length-j)).trans ((Nat.sub_le _ _).trans (list_length_le_code Nat.bits l))
    simp only [e,prodCode,pairBits_length,Typed.naturals,id_eq,Function.comp_apply,listCode_length_rev]
    omega
  unfold takeWeights
  rw [Procedure.Measured.congrFun]
  apply Procedure.Measured.comp _ _ _ hk
  apply Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1)
  rintro ⟨l,j⟩
  have h := listCode_length_drop_le Nat.bits (l.length-j) l.reverse
  rw [listCode_length_rev] at h
  simp only [e,prodCode,pairBits_length,Typed.naturals,id_eq,Function.comp_apply,Nat.one_mul]
  omega

/-- The binary subtotal fold already has a ninth-degree clock in the physical input list. -/
theorem measured_sumBinary :
    Procedure.Measured (fun l => (Typed.naturals l).length) 9 sumBinary id :=
  Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1) (by simp)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellEmitListCost

/-! # Native costs of compact record-list emitters

The original environment and list are retained through tabulation. Each actual
element is printed once, and the installed word concatenator sees the encoded
list of those emitted fragments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B : Type} {ea : A → List Bool} {eb : B → List Bool}

private def mapWork (x : A) (rows : List B) (C L : ℕ) :=
  C+((prodCode ea (listCode eb) (x,rows)).length+1)^9+
    (tabSpan (prodCode ea (listCode eb)) rows.length (x,rows) L)^2+1

private theorem flatten_meter {xs : List (List Bool)} {N S L : ℕ}
    (hn : xs.length = N) (hL : ∀ w ∈ xs, w.length ≤ L)
    (hs : (N+1)*(L+1)+1 ≤ S) :
    listJoinWords.meter xs ≤ 16*(listJoinWords.bound.eval 1+1)*S^2 := by
  have h := listCode_length_map_bound (id : List Bool → List Bool) id xs L hL
  simp only [id_eq,List.map_id_fun,hn] at h
  have hnle : N*(L+1) ≤ (N+1)*(L+1) := Nat.mul_le_mul_right _ (Nat.le_succ N)
  rw [show 2*L+2=2*(L+1) by ring,Nat.mul_left_comm N 2] at h
  have sq := Nat.pow_le_pow_left (by omega : (listCode id xs).length+1 ≤ 3*S) 2
  rw [Nat.mul_pow] at sq
  have cost := (cost_listJoinWords xs).trans (Nat.mul_le_mul_left _ sq)
  have hflat := flatten_length_le_code xs
  have ssq : S ≤ S^2 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ S) (show 1 ≤ 2 by decide)
  simp only [meter,id_eq]
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
  rw [show listJoinWords.bound.eval 1*(3^2*S^2) = 9*(listJoinWords.bound.eval 1*S^2) by ring] at cost
  omega

private theorem map_then_join {rows : A → List B} {words : A × List B → List (List Bool)}
    (hl : Procedure ea (listCode eb) rows) (p : Procedure (prodCode ea (listCode eb)) (listCode id) words)
    (x : A) {K C L : ℕ} (hnum : (words (x,rows x)).length = (rows x).length)
    (hout : ∀ w ∈ words (x,rows x), w.length ≤ L)
    (hcall : p.cost (x,rows x) ≤ K*((rows x).length+1)*(mapWork (ea := ea) (eb := eb) x (rows x) C L)) :
    (listJoinWords.comp (p.comp ((identity ea).pair hl))).meter x ≤
      (10^14*(K+1)*(listJoinWords.bound.eval 1+1))*
      (hl.meter x+((rows x).length+1)*(mapWork (ea := ea) (eb := eb) x (rows x) C L)) := by
  let env := (x,rows x)
  let N := (rows x).length
  let raw := (prodCode ea (listCode eb) env).length
  let S := tabSpan (prodCode ea (listCode eb)) N env L
  let V := mapWork (ea := ea) (eb := eb) x (rows x) C L
  let U := hl.meter x + (N+1)*V
  let J := listJoinWords.bound.eval 1+1
  let arg := (identity ea).pair hl
  let m := p.comp arg
  have hraw : raw+1 ≤ V := by
    have h : raw+1 ≤ (raw+1)^9 := Nat.le_self_pow (by decide) _
    change raw+1 ≤ C+(raw+1)^9+S^2+1
    omega
  have hsq : S^2 ≤ V := by change _ ≤ C+(raw+1)^9+S^2+1; omega
  have hnV : V ≤ (N+1)*V := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hu : (N+1)*V ≤ U := by dsimp [U]; omega
  have harg : (ea x).length+1 ≤ raw+1 := by
    simp only [raw,env,prodCode,pairBits_length]; omega
  have hK : 0 < K+1 := Nat.succ_pos K
  have hJ : 0 < J := Nat.succ_pos _
  have hkU : U ≤ (K+1)*J*U := Nat.le_mul_of_pos_left _ (Nat.mul_pos hK hJ)
  have hC : p.cost env ≤ (K+1)*J*U := by
    apply hcall.trans
    change K*(N+1)*V ≤ _
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul _ hu
    exact (Nat.le_succ K).trans (Nat.le_mul_of_pos_right _ hJ)
  have hlen := p.output_length_le_cost env
  have hp : p.meter env ≤ 4*((K+1)*J*U) := by
    change p.cost env+raw+(listCode id (words env)).length+1 ≤ _
    change _ ≤ raw+p.cost env at hlen
    omega
  have hs : (N+1)*(L+1)+1 ≤ S := by dsimp [S,tabSpan]; omega
  have hj := flatten_meter hnum hout hs
  change listJoinWords.meter (words env) ≤ 16*J*S^2 at hj
  have hjsq : J*S^2 ≤ (K+1)*J*U := by
    calc _ ≤ J*U := Nat.mul_le_mul_left _ (hsq.trans (hnV.trans hu))
         _ ≤ (K+1)*(J*U) := Nat.le_mul_of_pos_left _ hK
         _ = _ := (Nat.mul_assoc ..).symm
  have hid := meter_identity ea x
  have hi := meter_pair (identity ea) hl x
  have hm := meter_comp p arg x
  have hf := meter_comp listJoinWords m x
  change arg.meter x ≤ _ at hi
  change m.meter x ≤ 6*(arg.meter x+p.meter env) at hm
  change (listJoinWords.comp m).meter x ≤ 6*(m.meter x+listJoinWords.meter (words env)) at hf
  change (listJoinWords.comp m).meter x ≤ (10^14*(K+1)*J)*U
  have hhl : hl.meter x ≤ U := by dsimp [U]; omega
  rw [show (10^14*(K+1)*J)*U = 10^14*((K+1)*J*U) by ring]
  rw [Nat.mul_assoc] at hj
  omega

/-- True child bounds at the actual stored entries suffice for the nonindexed
record compiler. The list argument is evaluated once before mapping. -/
theorem meter_flatMapList (ea : A → List Bool) (eb : B → List Bool) (d : B) :
    ∃ P : ℕ, ∀ {rows : A → List B} {f : A → B → List Bool}
      (hl : Procedure ea (listCode eb) rows) (hf : Procedure (prodCode ea eb) id (fun z => f z.1 z.2))
      (x : A) {L C : ℕ},
      (∀ b ∈ rows x, (f x b).length ≤ L) → (∀ b ∈ rows x, hf.cost (x,b) ≤ C) →
      (flatMapList d hl hf).meter x ≤ P*(hl.meter x+((rows x).length+1)*
        (C+((prodCode ea (listCode eb) (x,rows x)).length+1)^9+
        (tabSpan (prodCode ea (listCode eb)) (rows x).length (x,rows x) L)^2+1)) := by
  obtain ⟨K,hK⟩ := cost_listMapWith ea eb (id : List Bool → List Bool) d []
  refine ⟨10^14*(K+1)*(listJoinWords.bound.eval 1+1),?_⟩
  intro rows f hl hf x L C hL hC
  let p := listMapWith d [] hf
  have h := hK hf (x,rows x) hL hC
  unfold flatMapList
  rw [meter_congrFun]
  apply map_then_join (K := K) (C := C) (L := L) hl p x (List.length_map ..) _ h
  intro w hw
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hw
  exact hL b hb

/-- The indexed compiler visits each stored record with its original ordinal.
Only the output length and clock at these specific child arguments are charged. -/
theorem meter_flatMapIdxList (ea : A → List Bool) (eb : B → List Bool) (d : B) :
    ∃ P : ℕ, ∀ {rows : A → List B} {f : A → ℕ → B → List Bool}
      (hl : Procedure ea (listCode eb) rows)
      (hf : Procedure (prodCode ea (prodCode Nat.bits eb)) id (fun z => f z.1 z.2.1 z.2.2))
      (x : A) {L C : ℕ},
      (∀ i : Fin (rows x).length, (f x i (rows x)[i]).length ≤ L) →
      (∀ i : Fin (rows x).length, hf.cost (x,i.val,(rows x)[i]) ≤ C) →
      (flatMapIdxList d hl hf).meter x ≤ P*(hl.meter x+((rows x).length+1)*
        (C+((prodCode ea (listCode eb) (x,rows x)).length+1)^9+
        (tabSpan (prodCode ea (listCode eb)) (rows x).length (x,rows x) L)^2+1)) := by
  obtain ⟨K,hK⟩ := cost_listMapIdxWith ea eb (id : List Bool → List Bool) d []
  refine ⟨10^14*(K+1)*(listJoinWords.bound.eval 1+1),?_⟩
  intro rows f hl hf x L C hL hC
  let p := listMapIdxWith d [] hf
  have h := hK hf (x,rows x) hL hC
  apply map_then_join (K := K) (C := C) (L := L) hl p x (List.length_mapIdx ..) _ h
  intro w hw
  have e := List.mem_iff_getElem.mp hw
  obtain ⟨i,hi,rfl⟩ := e
  have ht : i < (rows x).length := by simpa using hi
  rw [List.getElem_mapIdx]
  exact hL ⟨i,ht⟩

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryOuterCapacity

/-! # All genuine outer histories above a bounded bottom pack -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork
open scoped Classical

variable {k T : ℕ} {A : ℕ → Type*}
    (epoch : ∀ t, (Fin k → A t) → ProfileSum (A (t+1)))
    (good : ∀ t, A t → Prop) (closed : Capacity.Closed (outerSystem T epoch) good)
    (bottom : {a // good 0 a})

private theorem erase_repeat {X : Type*} {p : X → Prop} (x : {a // p a}) (n : ℕ) :
    Capacity.eraseLeaves n (repeatLeaf k x n) = repeatLeaf k x.val n := by
  induction n with
  | zero => rfl
  | succ n ih => exact funext fun _ => ih

/-- The public bounded-state verifier retains the entire original outer pack expansion.
The equivalence preserves the computed pack including its routing records. -/
theorem outer_bounded_indices :
    let S := Capacity.restrict (outerSystem T epoch) good closed
    let a := repeatLeaf k bottom T
    ∃ idx : (S.histories T le_rfl a).Index ≃ (packHistory bottom.val epoch T).Index,
      ∀ q, (packHistory bottom.val epoch T).term (idx q) = (state (S := S) T le_rfl a q).val := by
  intro S a
  have he := Capacity.history_equiv (outerSystem T epoch) good closed T le_rfl a
  rw [show Capacity.eraseLeaves T a = _ from erase_repeat bottom T] at he
  obtain ⟨f,hf⟩ := he
  exact ⟨f.trans (outerEquiv bottom.val epoch T le_rfl),fun q =>
    (outerEquiv_state bottom.val epoch T le_rfl (f q)).trans (hf q)⟩

variable {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)] {σ : Type*} [Fintype σ]
    (C : Codec (Capacity.restrict (outerSystem T epoch) good closed) G)
    (rep : Represents A W) (step : Steps k T W G)
    (ok : LocalCorrect C (fun j z a => rep j z a.val) step)
    (f : Frame σ (W 0)) (x : σ → Bool) (base : rep 0 (f.eval x) bottom.val)

include base in
private theorem leaf_repeated (n : ℕ) : LeafState (fun j z a => rep j z (a : {s // good j s}).val) x n
    (repeatLeaf k bottom n) (repeatLeaf k f n) := by
  induction n with
  | zero => exact base
  | succ n ih => exact fun _ => ih

/-- Fixed guessed bits above admissible leaves encode every original physical branch exactly
once, even when the mathematical factory accepts arbitrarily large packs on other inputs. -/
noncomputable def acceptedOuterBounded :
    (packHistory bottom.val epoch T).Index ≃
      {g : Slot k G T → Bool // flag step T le_rfl (repeatLeaf k f T) x g = true} :=
  (outer_bounded_indices epoch good closed bottom).choose.symm.trans
    (acceptedEquiv C (fun j z a => rep j z a.val) step ok T le_rfl _ _ x (leaf_repeated good bottom rep f x base T))

/-- On the accepted word for a genuine branch the circuit yields its original routed pack. -/
theorem acceptedOuterBounded_state (q : (packHistory bottom.val epoch T).Index) :
    rep T (output step T le_rfl (repeatLeaf k f T) x
      ((acceptedOuterBounded epoch good closed bottom C rep step ok f x base q).val))
      ((packHistory bottom.val epoch T).term q) := by
  let idx := (outer_bounded_indices epoch good closed bottom).choose
  have he := (outer_bounded_indices epoch good closed bottom).choose_spec (idx.symm q)
  change (packHistory bottom.val epoch T).term (idx (idx.symm q)) = _ at he
  rw [idx.apply_symm_apply q] at he
  rw [he]
  exact (semantics C (fun j z a => rep j z a.val) step ok T le_rfl _ _ x
    (leaf_repeated good bottom rep f x base T) _).2 (idx.symm q) rfl

include ok base in
/-- The original physical history sum equals the public bit sum on the bounded-state DAG. -/
theorem sum_outer_bounded {R : Type*} [AddCommMonoid R] (readout : (W T → Bool) → R) (value : A T → R)
    (hr : ∀ z s, rep T z s → readout z = value s) :
    (∑ g : Slot k G T → Bool, if flag step T le_rfl (repeatLeaf k f T) x g then
      readout (output step T le_rfl (repeatLeaf k f T) x g) else 0) =
      ∑ q, value ((packHistory bottom.val epoch T).term q) := by
  rw [sum_transcripts C (fun j z a => rep j z a.val) step ok T le_rfl _ _ x
    (leaf_repeated good bottom rep f x base T) readout (fun a => value a.val) (fun z a h => hr z a.val h)]
  let idx := (outer_bounded_indices epoch good closed bottom).choose
  rw [← idx.sum_comp]
  exact Finset.sum_congr rfl fun q _ => congrArg value ((outer_bounded_indices epoch good closed bottom).choose_spec q).symm

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
