module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0150
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0111
public import OAI.Computability.BorderVNP.PlaneProof.S0149
public import OAI.Computability.BorderVNP.PlaneProof.S0091
public import OAI.Computability.BorderVNP.PlaneProof.S0122
public import OAI.Computability.BorderVNP.PlaneProof.S0140
public import OAI.Computability.BorderVNP.PlaneProof.S0070
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0151
public import OAI.Computability.BorderVNP.PlaneProof.S0142
public import OAI.Computability.BorderVNP.PlaneProof.S0115
public import OAI.Computability.BorderVNP.PlaneProof.S0129

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeISAHeaderInstallVolume

/-! # Computing the oriented selector volume with fixed native arithmetic -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A fixed number of accumulator instructions. The second source is unchanged. -/
def repeatOp (op : BinaryOp) (x y : Reg) : ℕ → Code
  | 0 => .nop
  | k+1 => .seq (repeatOp op x y k) (.binary op x x y)

/-- Each repeated arithmetic instruction is deterministic. -/
theorem repeatOp_deterministic (op : BinaryOp) (x y : Reg) (k : ℕ) :
    (repeatOp op x y k).deterministic = true := by
  induction k <;> simp [repeatOp,Code.deterministic, *]

private theorem repeat_effect (w : ℕ) (pub : Arg → ℕ) (z : NatState) (op : BinaryOp) (x y : Reg)
    (sep : y ≠ x) (f : ℕ → ℕ) (start : f 0 = z.reg x) (step : ∀ i, f (i+1) = addressOp op (f i) (z.reg y))
    (k : ℕ) (fits : ∀ i < k, addressOpFits w op (f i) (z.reg y)) :
    (repeatOp op x y k).fixedSafe w pub z ∧
    (repeatOp op x y k).fixedEval pub z = ⟨Function.update z.reg x (f k), z.mem⟩ := by
  induction k with
  | zero => simp [repeatOp,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,Code.evalNat,start]
  | succ k ih =>
    obtain ⟨safe,out⟩ := ih (fun i hi => fits i (by omega))
    simp only [repeatOp,Code.fixedSafe,Code.fixedEval,out,safe,true_and,Code.safeReadOnly,
      Code.evalNat,Function.update_self,Function.update_of_ne sep,Function.update_idem,← step]
    exact ⟨fits k (by omega),trivial⟩

/-- The fixed unrolling realizes the accumulator recurrence with exactly its final
natural value, preserving every other register and all of memory. -/
theorem repeatOp_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (op : BinaryOp) (x y : Reg) (sep : y ≠ x) (k : ℕ)
    (f : ℕ → ℕ) (start : f 0 = readings s x)
    (step : ∀ i, f (i+1) = addressOp op (f i) (readings s y))
    (fits : ∀ i < k, addressOpFits w op (f i) (readings s y)) :
    BoundedRun pub mac (repeatOp op x y k) s m (k+1) (fun z =>
      z.reg = Function.update (readings s) x (f k) ∧ z.mem = readings m) := by
  obtain ⟨safe,out⟩ := repeat_effect w (readings pub) (.ofWords s m) op x y sep f start step k fits
  have slots (i : ℕ) : (repeatOp op x y i).slots = i+1 := by
    induction i with
    | zero => rfl
    | succ j ih => simp [repeatOp,Code.slots,ih]
  apply (Code.runFixed _ pub mac s m safe).mono (slots k).le
  rintro _ rfl
  rw [out]
  exact ⟨rfl,rfl⟩

/-- Power by the alphabet-pair radix followed by fixed selector-width scaling. -/
def volumeCode (n bits : ℕ) : Code := .seq (repeatOp .mul 40 36 n) (repeatOp .add 27 40 bits)

private theorem pow_le_max {i n : ℕ} (x : ℕ) (hi : i ≤ n) : x^i ≤ max 1 (x^n) := by
  by_cases hx : 0 < x
  · exact (pow_le_pow_right' hx hi).trans (le_max_right ..)
  · obtain rfl : x = 0 := by omega
    cases i <;> simp

/-- The fixed program returns the selector volume without a large immediate operand. -/
theorem volumeCode_run {w n bits : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Inputs) (fit : l.Fits w n bits (readings pub 0))
    (p40 : readings s 40 = 2*l.blocks) (p36 : readings s 36 = l.d.choose 2) (p27 : readings s 27 = 0) :
    BoundedRun pub mac (volumeCode n bits) s m ((n+1)+(bits+1)) (fun z =>
      z.reg 27 = l.volume n bits ∧ (∀ j : Reg, j ≠ 27 → j ≠ 40 → z.reg j = readings s j) ∧
      z.mem = readings m) := by
  let f (k : ℕ) := 2*l.blocks*(l.d.choose 2)^k
  have recur (i : ℕ) : f (i+1) = addressOp .mul (f i) (readings s 36) := by
    simp [f,p36,addressOp,pow_succ,Nat.mul_assoc]
  have prefixFit (i : ℕ) (hi : i < n) : addressOpFits w .mul (f i) (readings s 36) := by
    change addressOp .mul (f i) (readings s 36) < _
    rw [← recur]
    exact (Nat.mul_le_mul_left _ (pow_le_max _ hi)).trans_lt fit.packets
  have first := repeatOp_run pub mac s m .mul 40 36 (by decide) n f (by simp [f,p40]) recur prefixFit
  apply first.seq
  rintro t mt ⟨regs,mem⟩
  have t40 : readings t 40 = f n := by rw [show readings t = _ from regs,Function.update_self]
  have t27 : readings t 27 = 0 := by rw [show readings t = _ from regs,Function.update_of_ne (by decide : (27:Reg) ≠ 40),p27]
  let g (k : ℕ) := f n * k
  have recg (i : ℕ) : g (i+1) = addressOp .add (g i) (readings t 40) := by
    simp [g,t40,addressOp,Nat.mul_succ]
  have bound (i : ℕ) (hi : i < bits) : addressOpFits w .add (g i) (readings t 40) := by
    change addressOp .add (g i) (readings t 40) < _
    rw [← recg]
    exact (Nat.mul_le_mul_left _ hi).trans_lt fit.volume
  apply (repeatOp_run pub mac t mt .add 27 40 (by decide) bits g (by simp [g,t27]) recg bound).mono le_rfl
  rintro z ⟨rz,mz⟩
  refine ⟨by rw [rz,Function.update_self]; rfl,?_,mz.trans mem⟩
  intro j j27 j40
  rw [rz,Function.update_of_ne j27,show readings t = _ from regs,Function.update_of_ne j40]

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAHeaderInstallWriter

/-! # Writing the thirteen static fields into physical memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM Packing.Directory.ISA

/-- Registers in the order used by the decoder of the secondary header. -/
def columns : List Reg := [21,22,23,24,25,26,27,28,29,30,31,32,33]

/-- All thirteen stores give exactly the specified secondary memory image. -/
theorem write_run {w n bits : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Inputs) (fit : l.Fits w n bits (readings pub 0))
    (st : Static l (readings s)) (vol : readings s 27 = l.volume n bits)
    (cw : readings s 31 = Nat.clog 2 l.a) (rw : readings s 32 = Nat.clog 2 (l.cap+1)) :
    BoundedRun pub mac (pushWords columns) s m 27 (fun z => z.mem = l.image n bits (readings m)) := by
  have room : l.header+13 < 2^w := by have h := fit.bank; unfold Inputs.packetBase at h; omega
  have h20 : s 20 = DiagonalResidueRAM.word w l.header := Fin.ext <| st.header.trans
    (DiagonalResidueRAM.word_val _ _ (by omega)).symm
  have hw : 1 < 2^w := by omega
  have h1 : s 1 = 1 := Fin.ext <| st.one.trans (by simp [Nat.mod_eq_of_lt hw])
  obtain ⟨es,run,cost⟩ := pushWords_runs pub mac columns s m l.header h20 h1 room (by decide)
  refine ⟨es,_,_,run,cost.le,?_⟩
  change readings (putWords m l.header (columns.map s)) = _
  funext addr
  by_cases h : l.header ≤ addr ∧ addr < l.header+13
  · simp only [Inputs.image, h]
    let i : Fin (columns.map s).length := ⟨addr-l.header,by change _ < 13; omega⟩
    have hi : l.header+i.val = addr := by dsimp [i]; omega
    have read := putWords_read m l.header (columns.map s) i
    rw [hi] at read
    change (putWords m l.header (columns.map s) addr).val = _
    rw [read]
    change ((columns.map s)[i.val]).val = l.value n bits i.val
    generalize i = k
    obtain ⟨k,hk⟩ := k
    change k < 13 at hk
    rcases st with ⟨_,_,h21,h22,h23,h24,h25,h26,h28,h29,h30,h33⟩
    change (s _).val = _ at h21 h22 h23 h24 h25 h26 h28 h29 h30 h33 vol cw rw
    interval_cases k <;> simp [columns,Inputs.value, *]
  · simp only [Inputs.image, h, ite_false,readings]
    rw [putWords_outside _ _ _ _ (by change addr < l.header ∨ l.header+13 ≤ addr; omega)]

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelTraffic

/-! # Traffic rows and initial cache decoded from public memory

A row whose endpoints coincide was absorbed into its cell. It has zero live width in the
balancing calculation. This convention also represents empty slots in the public array.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open MeanChoice RoutingISA.LabelTrial Finset
open scoped BigOperators

/-- Interpret a physical cable triple on the actual finite set of cells. -/
def Cable.traffic {n : ℕ} (e : Cable) (hs : e.src < n) (hd : e.dst < n) : Traffic (Fin n) :=
  .cable ⟨e.src,hs⟩ ⟨e.dst,hd⟩ (liveWidth e)

/-- The complete oriented traffic table, read from three-word cable and seven-word delivery rows. -/
def fromTables (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) :
    Fin l.cableCount ⊕ Fin l.deliveryCount → Traffic (Fin l.cells)
  | .inl i => (cableAt l m i).traffic (ep.cables i i.isLt).1 (ep.cables i i.isLt).2
  | .inr i => .delivery ⟨(deliveryAt l m i).1,ep.deliveries i i.isLt⟩ (deliveryAt l m i).2

/-- Prefix totals sum exactly the consecutive public ordinals. -/
theorem sumWidth_eq_fin (f : ℕ → ℕ) (n : ℕ) : sumWidth f n = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [sumWidth]
  | succ n ih => rw [sumWidth,ih,Fin.sum_univ_castSucc]; rfl

/-- Initialization writes the cache for the empty set of assigned cells at every cable bin. -/
theorem empty_cable_cache (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) {z : ℕ}
    (x : Fin l.cells → Fin (z+1)) (u v : Fin (z+1)) :
    cache (fromTables l m ep) ∅ x (.inl (u,v)) = sumWidth (liveWidth ∘ cableAt l m) l.cableCount := by
  simp [cache,Fintype.sum_sum_type,fromTables,Cable.traffic,rowNat,factor,sumWidth_eq_fin]

/-- Initialization uses the common denominator `Z²` also for each single-ended delivery bin. -/
theorem empty_data_cache (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) {z : ℕ}
    (x : Fin l.cells → Fin (z+1)) (u : Fin (z+1)) :
    cache (fromTables l m ep) ∅ x (.inr u) = sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount*(z+1) := by
  simp [cache,Fintype.sum_sum_type,fromTables,Cable.traffic,rowNat,factor,sumWidth_eq_fin,Finset.sum_mul]

/-- The full volume used in the word bound counts exactly the live cable widths and incoming data. -/
theorem totalWidth_tables (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) :
    totalWidth (fromTables l m ep) = sumWidth (liveWidth ∘ cableAt l m) l.cableCount +
      sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount := by
  simp only [totalWidth,Fintype.sum_sum_type,fromTables,Cable.traffic,Traffic.width,sumWidth_eq_fin,Function.comp_apply]

/-- The contribution of one live triple at its source or destination. -/
def Cable.atCell (e : Cable) (c : ℕ) (f : Incident → ℕ) : ℕ :=
  if e.src = e.dst then 0 else
    (if c = e.src then f ⟨0,e.dst,e.width⟩ else 0) +
    (if c = e.dst then f ⟨1,e.src,e.width⟩ else 0)

private theorem Cable.prepend_sum (e : Cable) (c : ℕ) (xs : List Incident) (f : Incident → ℕ) :
    ((e.prepend c xs).map f).sum = (xs.map f).sum+e.atCell c f := by
  unfold prepend atCell
  split_ifs <;> simp_all [Nat.add_comm,Nat.add_assoc]

/-- Summing the actual linked rows is identical to summing the relevant incident contribution
from the original public triples, including missing and same-cell rows. -/
theorem incidents_sum (rows : ℕ → Cable) (c n : ℕ) (f : Incident → ℕ) :
    ((incidents rows c n).map f).sum = ∑ i : Fin n, (rows i).atCell c f := by
  induction n with
  | zero => simp [incidents]
  | succ n ih => rw [incidents,Cable.prepend_sum,ih,Fin.sum_univ_castSucc]; rfl

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelISAPassRoom

/-! # Word and address bounds for the complete label pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

/-- The scored partial sums increase with the number of visited bins. -/
theorem PassBins.score_mono (b : PassBins) (m : ℕ → ℕ) : Monotone (b.score m) :=
  monotone_nat_of_le_succ fun i => by rw [b.score_succ]; omega

/-- The trial's full score bounds every intermediate score and each multiplication. -/
theorem PassRoom.trial (p : Frame) (w c v : ℕ) (m : ℕ → ℕ) (es : List Incident)
    (initial : ∀ i < p.Z^2+p.Z, p.room w c v i m es)
    (cap : p.score c m es v < 2^w) : PassRoom p w c v m es false := by
  refine ⟨initial,fun _ _ => rfl,?_⟩
  intro i hi
  let b := p.bins c v m es
  change 0 + b.score m i + m (b.addr i) * b.after i < 2^w
  rw [Nat.zero_add, ← b.score_succ]
  exact (b.score_mono m (Nat.succ_le_of_lt hi)).trans_lt cap

/-- Disjoint cache segments assign a unique physical address to every bin ordinal. -/
theorem Frame.cacheAddr_inj (p : Frame)
    (segments : p.cables+p.Z^2 ≤ p.data ∨ p.data+p.Z ≤ p.cables)
    {i j : ℕ} (hi : i < p.Z^2+p.Z) (hj : j < p.Z^2+p.Z) (eq : p.cacheAddr i = p.cacheAddr j) :
    i = j := by
  unfold cacheAddr at eq
  split at eq <;> split at eq <;> omega

/-- A commit can use initial fit bounds at every bin, since earlier writes touch
distinct cache addresses and leave the scanner's input words intact. -/
theorem PassRoom.commit (p : Frame) (w c v : ℕ) (m : ℕ → ℕ) (es : List Incident)
    (initial : ∀ i < p.Z^2+p.Z, p.room w c v i m es)
    (segments : p.cables+p.Z^2 ≤ p.data ∨ p.data+p.Z ≤ p.cables)
    (off : ∀ a ∈ p.probes c m es, ∀ j < p.Z^2+p.Z, a ≠ p.cacheAddr j)
    (safe : ∀ i < p.Z^2+p.Z,
      let b := p.bins c v m es
      b.before i ≤ m (b.addr i) ∧ m (b.addr i) - b.before i + b.after i < 2^w) :
    PassRoom p w c v m es true := by
  let b := p.bins c v m es
  have transport (i : ℕ) (hi : i < p.Z^2+p.Z) := p.pass_room true w c v i m es (initial i hi)
    (fun a ha j hj => off a ha j (hj.trans hi))
  refine ⟨fun i hi => (transport i hi).1,fun i hi => (transport i hi).2,?_⟩
  intro i hi
  have orig : b.image m i (b.addr i) = m (b.addr i) := b.image_off m i (b.addr i) (by
    intro j hj eq
    exact (Nat.ne_of_gt hj) (p.cacheAddr_inj segments hi (hj.trans hi) eq))
  change b.before i ≤ b.image m i (b.addr i) ∧ b.image m i (b.addr i)-b.before i+b.after i < 2^w
  rw [orig]
  exact safe i hi

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedRows

/-! # Executing the physical packet and singleton iterators

The only varying code is the local work for a selected packet or bit family.
Candidate generation, digit validation, address preparation, counter advance,
and skipped candidates use fixed ordinary instructions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube Cube.Physical.Owned

variable {n d blocks w : ℕ}

/-- Input registers for an owned packet row. -/
def packetReady (i : Fin (n+1)) (pair : Symbols d) (stride base cursor : ℕ) (z : NatState) : Prop :=
  z.reg 0 = 0 ∧ z.reg 1 = 1 ∧ z.reg 2 = 2 ∧ z.reg 10 = d ∧ z.reg 11 = d*d ∧
  z.reg 12 = (d*d)^i.val ∧ z.reg 13 = blocks ∧ z.reg 14 = pair.val.1.val ∧
  z.reg 15 = pair.val.2.val ∧ z.reg 16 = stride ∧ z.reg 17 = base ∧ z.reg 18 = cursor ∧
  z.reg 19 = packetTrials n d blocks

/-- Register-level address delivered to the packet callback. -/
def packetAt (i : Fin (n+1)) (pair : Symbols d) (stride base : ℕ)
    (t : Fin (packetTrials n d blocks)) (z : NatState) : Prop :=
  let k := trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val t.val
  z.reg 24 = base+k*stride ∧ z.reg 25 = t.val/blocks%2 ∧ z.reg 26 = k

/-- The full local packet loop runs exactly the successful checks on the
physical row. Its output contains their accumulated state in the invariant. -/
theorem packetRow_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (i : Fin (n+1)) (pair : Symbols d) (stride base : ℕ) (body : Code)
    (cost : Fin (packetTrials n d blocks) → ℕ) (good : Fin (packetTrials n d blocks) → Prop)
    (I : ℕ → NatState → Prop) (stable : stableLow I)
    (regs : ∀ k z, I k z → packetReady (blocks := blocks) i pair stride base k z)
    (fit : packetTrials n d blocks < 2^w) (hs : 0 < stride)
    (room : ∀ t : Fin (packetTrials n d blocks),
      base + trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val t.val * stride < 2^w)
    (visit : ∀ t, packetTrialValid t → ∀ s m, I t.val (.ofWords s m) →
      packetAt i pair stride base t (.ofWords s m) →
      TestRun pub macros body s m (cost t) (good t) (nextAt I 18 t.val))
    (skip : ∀ t : Fin (packetTrials n d blocks), ¬packetTrialValid t →
      ∀ z, I t.val z → I (t.val+1) (increment 18 z))
    (s : Bank w) (m : Memory w) (start : I 0 (.ofWords s m)) :
    TestRun pub macros (rowLoop (packetCandidate n) body) s m
      ((∑ t : Fin (packetTrials n d blocks), (6*n+22 + if packetTrialValid t then cost t else 1))+1)
      (∀ t, packetTrialValid t → good t) (I (packetTrials n d blocks)) := by
  apply finiteRow_run pub macros (packetCandidate n) body (6*n+19) cost packetTrialValid good
    (packetAt i pair stride base) I fit stable ?_ ?_ (packetCandidate_deterministic n) visit skip s m start
  · intro k z hi
    obtain ⟨_,h1,_,_,_,_,_,_,_,_,_,hc,hN⟩ := regs k z hi
    exact ⟨h1,hc,hN⟩
  · intro t u mu hi
    obtain ⟨r0,r1,r2,r10,r11,r12,r13,r14,r15,r16,r17,r18,_⟩ := regs t.val _ hi
    apply (packetCandidate_run pub macros u mu i pair t r0 r1 r2 r10 r11 r12 r13 r14 r15
      r16 r17 r18 hs (room t)).mono le_rfl
    rintro z ⟨a,o,k,f,hl,hm⟩
    exact ⟨⟨a,o,k⟩,f,hl,hm⟩

/-- Input registers for one orientation of a singleton row. -/
def singleReady (i : Fin (n+1)) (a b : Fin d) (cursor : ℕ) (z : NatState) : Prop :=
  z.reg 0 = 0 ∧ z.reg 1 = 1 ∧ z.reg 10 = d ∧ z.reg 11 = d^n ∧ z.reg 12 = d^i.val ∧
  z.reg 14 = a.val ∧ z.reg 15 = b.val ∧ z.reg 18 = cursor ∧ z.reg 19 = singlePairTrials n d

/-- The callback reads the actual full label codes of the two endpoints. -/
def singleAt (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d)) (z : NatState) : Prop :=
  let p := (singleOrderedPairs i a b t).val
  z.reg 24 = (finFunctionFinEquiv p.1).val ∧ z.reg 25 = (finFunctionFinEquiv p.2).val

/-- The singleton family fragment is entered only for actual singleton pairs,
where registers 24 and 25 contain the true ordered endpoint labels. -/
theorem singleRow_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (i : Fin (n+1)) (a b : Fin d) (body : Code) (cost : Fin (singlePairTrials n d) → ℕ)
    (good : Fin (singlePairTrials n d) → Prop) (I : ℕ → NatState → Prop) (stable : stableLow I)
    (regs : ∀ k z, I k z → singleReady i a b k z)
    (fit : singlePairTrials n d < 2^w) (labels : d^(n+1) ≤ 2^w)
    (visit : ∀ t, singleTrialValid i a b t → ∀ s m, I t.val (.ofWords s m) →
      singleAt i a b t (.ofWords s m) →
      TestRun pub macros body s m (cost t) (good t) (nextAt I 18 t.val))
    (skip : ∀ t : Fin (singlePairTrials n d), ¬singleTrialValid i a b t →
      ∀ z, I t.val z → I (t.val+1) (increment 18 z))
    (s : Bank w) (m : Memory w) (start : I 0 (.ofWords s m)) :
    TestRun pub macros (rowLoop (singleCandidate n) body) s m
      ((∑ t : Fin (singlePairTrials n d), (6*n+20 + if singleTrialValid i a b t then cost t else 1))+1)
      (∀ t, singleTrialValid i a b t → good t) (I (singlePairTrials n d)) := by
  apply finiteRow_run pub macros (singleCandidate n) body (6*n+17) cost (singleTrialValid i a b)
    good (singleAt i a b) I fit stable ?_ ?_ (singleCandidate_deterministic n) visit skip s m start
  · intro k z hi
    obtain ⟨_,h1,_,_,_,_,_,hc,hN⟩ := regs k z hi
    exact ⟨h1,hc,hN⟩
  · intro t u mu hi
    obtain ⟨r0,r1,r10,r11,r12,r14,r15,r18,_⟩ := regs t.val _ hi
    apply (singleCandidate_run pub macros u mu i a b t r0 r1 r10 r11 r12 r14 r15 r18
      (Fin.isLt _ |>.trans_le labels) (Fin.isLt _ |>.trans_le labels)).mono le_rfl
    rintro z ⟨src,dst,f,hl,hm⟩
    exact ⟨⟨src,dst⟩,f,hl,hm⟩

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedTraceScan

/-! # Chronological private words of the owned-row scanner

This version records every callback's actual private bits. Rejected digit
candidates fall through without consuming a bit. The native counter, fixed
preparation, and branch guards are included in the tick bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM DiagonalResidueRAM Finset

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Raw physical state after advancing a word-sized cursor using its unit register. -/
def bumpBank (s : Bank w) (cursor : Reg) : Bank w :=
  Function.update s cursor (s cursor + s 1)

private theorem bump_run (cursor : Reg) (s : Bank w) (m : Memory w) :
    TraceRun pub mac (.binary .add cursor cursor 1) s m [] 1 (fun t mt => t = bumpBank s cursor ∧ mt = m) := by
  have r : Runs pub mac (.binary .add cursor cursor 1) s m [tick w] (bumpBank s cursor) m :=
    Runs.localStep m rfl rfl
  exact ⟨_,_,_,r,by simp [TraceOK,tick],le_rfl,rfl,rfl⟩

/-- The chronological concatenation of private bits from the selected row
candidates, as a list indexed by the finite local counter. -/
def rowChoices {N : ℕ} (select : Fin N → Prop) [DecidablePred select] (bs : Fin N → List Bool) :=
  (List.ofFn fun t => if select t then bs t else []).flatten

/-- A full native row for prescribed local private bits. Preparation preserves
the actual word bank invariants needed by the physical scatter callback. -/
theorem traceRow_run {N : ℕ} (candidate body : Code) (prep : ℕ)
    (select : Fin N → Prop) [DecidablePred select] (bs : Fin N → List Bool) (cost : Fin N → ℕ)
    (I : ℕ → Bank w → Memory w → Prop) (P : Fin N → Bank w → Memory w → Prop)
    (regs : ∀ k s m, I k s m → readings s 18 = k ∧ readings s 19 = N)
    (prepare : ∀ (t : Fin N) s m, I t.val s m → TraceRun pub mac candidate s m [] prep (P t))
    (flag : ∀ t s m, P t s m → (s 40 = s 1 ↔ select t))
    (visit : ∀ t, select t → ∀ s m, P t s m → TraceRun pub mac body s m (bs t) (cost t)
      (fun u mu => I (t.val+1) (bumpBank u 18) mu))
    (skip : ∀ t, ¬select t → ∀ s m, P t s m → I (t.val+1) (bumpBank s 18) m)
    (s : Bank w) (m : Memory w) (start : I 0 s m) :
    TraceRun pub mac (rowLoop candidate body) s m (rowChoices select bs)
      ((∑ t : Fin N, (prep+3 + if select t then cost t else 1))+1) (I N) := by
  let b (k : ℕ) := if h : k < N then (if select ⟨k,h⟩ then bs ⟨k,h⟩ else []) else []
  let v (k : ℕ) := if h : k < N then (if select ⟨k,h⟩ then cost ⟨k,h⟩ else 1) else 1
  have step k (hk : k < N) s m (hi : I k s m) :
      TraceRun pub mac (.seq candidate (.seq (.ifEq 40 1 body .nop) (.binary .add 18 18 1))) s m
        (b k) (prep+(1+v k+1)) (I (k+1)) := by
    let t : Fin N := ⟨k,hk⟩
    have selectRun u mu (hu : P t u mu) :
        TraceRun pub mac (.ifEq 40 1 body .nop) u mu (b k) (1+v k)
          (fun a ma => I (k+1) (bumpBank a 18) ma) := by
      apply TraceRun.branch
      by_cases valid : select t
      · have he := (flag t u mu hu).mpr valid
        have ht : select ⟨k,hk⟩ := valid
        simpa [he,b,v,hk,t,ht] using visit t valid u mu hu
      · have he := (flag t u mu hu).not.mpr valid
        have no : Runs pub mac .nop u mu [tick w] u mu := Runs.localStep mu rfl rfl
        have eqn : b k = [] := by simp [b,hk,← show t = ⟨k,hk⟩ from rfl,valid]
        rw [ite_eq_right he,eqn,show v k = 1 by simp [v,hk,← show t = ⟨k,hk⟩ from rfl,valid]]
        exact ⟨_,_,_,no,by simp [TraceOK,tick],le_rfl,skip t valid u mu hu⟩
    have step' := (prepare t s m hi).seq (fun u mu hu =>
      (selectRun u mu hu).seq (fun a ma ha => (bump_run 18 a ma).mono le_rfl
        (fun z mz ⟨hz,hm⟩ => hz ▸ hm ▸ ha)))
    simpa only [List.nil_append,List.append_nil] using step'
  have run := trace_counted 18 19 _ N (fun k => prep+(1+v k+1)) b I regs step 0 (Nat.zero_le _) s m start
  have same : (List.range' 0 (N-0)).flatMap b = rowChoices select bs := by
    simp only [Nat.sub_zero,← List.range_eq_range',rowChoices, List.flatMap_def]
    apply congrArg List.flatten
    apply List.ext_getElem (by simp)
    intro i h _
    have hi : i < N := by simpa using h
    simp [b,hi]
  rw [same] at run
  apply run.mono ?_ (fun _ _ h => h)
  rw [Nat.Ico_zero_eq_range,← Fin.sum_univ_eq_sum_range]
  apply Nat.add_le_add_right
  apply sum_le_sum
  intro t _
  have eqn : v t.val = if select t then cost t else 1 := by
    unfold v; rw [dite_eq_left t.isLt]
  rw [eqn]
  omega

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowScan

/-! # Clearing and comparing an incident declaration row

Both operations visit exactly the number of cube coordinates. Clearing precedes
each owned role, including the second role when both endpoints have one team.
Comparison uses that row's two addresses and leaves the shared table intact.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM CubeLengths

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- Clear the addressed coordinate and advance the local cursor. -/
def clearBody : Code := .block [.binary .add 62 58 56, .store 62 0, .binary .add 56 56 1]

/-- Clear one incident row of the true subtotal array before tallying it. -/
def clear : Code := .whileLt 56 57 clearBody

/-- Compare this row's local subtotal to the saved declaration at all coordinates. -/
def compare : Code := .whileLt 56 57 rowBody

/-- The physically cleared interval contains exactly the required zero initialization. -/
theorem clear_run (r : Bank w) (m : Memory w) (base a : ℕ)
    (zero : readings r 0 = 0) (one : readings r 1 = 1) (start : readings r 56 = 0)
    (dim : readings r 57 = a) (ptr : readings r 58 = base) (room : base+a ≤ 2^w) :
    BoundedRun pub mac clear r m (4*a+1) (fun z => z.mem = zeroPrefix base a (readings m)) := by
  let P (k : ℕ) (z : NatState) := z.reg 0 = 0 ∧ z.reg 1 = 1 ∧ z.reg 56 = k ∧
    z.reg 57 = a ∧ z.reg 58 = base ∧ z.mem = zeroPrefix base k (readings m)
  have step (k : ℕ) (hk : k < a) (t : Bank w) (mt : Memory w) (hs : P k (.ofWords t mt)) :
      BoundedRun pub mac clearBody t mt 3 (P (k+1)) := by
    let z := NatState.ofWords t mt
    obtain ⟨h0,h1,h56,h57,h58,hm⟩ := hs
    change z.reg 0 = 0 at h0
    change z.reg 1 = 1 at h1
    change z.reg 56 = k at h56
    change z.reg 57 = a at h57
    change z.reg 58 = base at h58
    change z.mem = _ at hm
    have inc : k+1 < 2^w := by have := (r 57).isLt; change readings r 57 < _ at this; omega
    have addr : base+k < 2^w := by omega
    have safe : clearBody.fixedSafe w (readings pub) z := by
      simp (config := {decide := true}) [clearBody,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
        Code.evalNat,addressOpFits,h56,h58,h1,addr,inc]
    apply (clearBody.runFixed pub mac t mt safe).mono (by decide)
    rintro y rfl
    change P (k+1) (clearBody.fixedEval _ z)
    simp (config := {decide := true}) [P,clearBody,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      h0,h1,h56,h57,h58,hm,extend_zeroPrefix]
  have init : P 0 (.ofWords r m) :=
    ⟨zero,one,start,dim,ptr,by funext x; simp [zeroPrefix,NatState.ofWords]⟩
  apply (run_counted_loop pub mac 56 57 clearBody a 3 P (fun _ _ h => ⟨h.2.2.1,h.2.2.2.1⟩)
    step 0 (Nat.zero_le _) r m init).mono (by omega)
  exact fun _ h => h.2.2.2.2.2

private theorem evalReqEq (x y : Reg) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).evalNat p m s = s := by simp [requireEq,Code.evalNat]

private theorem safeReqEq (x y : Reg) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).safeReadOnly w p m s ↔ s x = s y := by simp [requireEq,Code.safeReadOnly]

private theorem fitReqEq (x y : Reg) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).relaxReject.safeReadOnly w p m s := by
  simp [requireEq,Code.relaxReject,Code.safeReadOnly]

/-- The local guard accepts exactly pointwise equality between the addressed
rows. The runtime scan never modifies memory or caller registers below 56. -/
theorem compare_run (r : Bank w) (m : Memory w) (A B N : ℕ)
    (cur : readings r 56 = 0) (lim : readings r 57 = N) (left : readings r 58 = A)
    (right : readings r 59 = B) (one : readings r 60 = 1)
    (fitA : A+N ≤ 2^w) (fitB : B+N ≤ 2^w) :
    TestRun pub mac compare r m (N*(rowBody.slots+1)+1)
      (∀ j : Fin N, readings m (A+j.val) = readings m (B+j.val))
      (Kept (readings r) (readings m)) := by
  let p := readings pub
  let mem := readings m
  let I := ScanState (readings r) mem N A B (readings r 61)
  let good j := mem (A+j) = mem (B+j)
  have step (i : ℕ) (hi : i < N) (t : Bank w) (mt : Memory w) (hs : I i (.ofWords t mt)) :
      TestRun pub mac rowBody t mt rowBody.slots (good i) (I (i+1)) := by
    have a : A+i < 2^w := by omega
    have b : B+i < 2^w := by omega
    have inc : i+1 < 2^w := by have := (r 57).isLt; change readings r 57 < _ at this; omega
    have h56 : readings t 56 = i := hs.cursor
    have h58 : readings t 58 = A := hs.left
    have h59 : readings t 59 = B := hs.right
    have h60 : readings t 60 = 1 := hs.one
    have hm : readings mt = mem := hs.kept.1
    apply readTest _ t mt _ _ (by decide)
    · change (Code.block [.binary .add 62 58 56, .load 62 62, .binary .add 63 59 56,
        .load 63 63, (requireEq 62 63).relaxReject, .binary .add 56 56 60]).safeReadOnly _ _ _ _
      simp (config := {decide := true}) [Code.block,Code.safeReadOnly,Code.evalNat_relaxReject,
        evalReqEq,fitReqEq,Code.evalNat,addressOp,addressOpFits,h56,h58,h59,h60,a,b,inc]
    · simp (config := {decide := true}) [rowBody,Code.block,safeReqEq,Code.safeReadOnly,evalReqEq,Code.evalNat,
        addressOp,addressOpFits,h56,h58,h59,h60,hm,a,b,inc,good]
    · refine ⟨keptEval _ _ (by decide) hs.kept,?_,?_,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [rowBody,Code.block,evalReqEq,Code.evalNat,addressOp,
          h56,h58,h59,h60] <;> first | exact hs.limit | exact hs.value
  have init : I 0 (.ofWords r m) := ⟨⟨rfl,fun _ _ => rfl⟩,cur,lim,left,right,one,rfl⟩
  apply (test_counted_loop 56 57 rowBody N (fun _ => rowBody.slots) good I
    (fun _ _ hs => ⟨hs.cursor,hs.limit⟩) step 0 (Nat.zero_le _) r m init).mono
  · simp [Finset.sum_const]
  · simp only [Nat.zero_le, good, mem]
    exact ⟨fun h j => h j.val trivial j.isLt, fun h j _ hj => h ⟨j,hj⟩⟩
  · exact fun _ h => h.kept

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDirectoryNative

/-! # Native execution and uniqueness of the populated delivery table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- For a sufficiently large word and disjoint placement tables, the actual signed native
machine accepts the directory construction uniquely. It publishes the required ordered
intervals, makes no guesses, and adds only positive signs. The tick cost is at most a
constant per team/site in the sparse grid. -/
theorem native_directory {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (B : ℕ) :
    let d := frameLayout (readings pub) (readings m)
    let f := frameField (readings pub) (readings m)
    let pp := placement (readings m) (f 64)
    let lp := placement (readings m) (f 65)
    let rows := d.directory pp lp
    0 < d.teams → 0 < d.processors → 0 < d.block → 0 < d.literal/2 →
    d.fields ≤ 2 → d.processors*d.literal ≤ d.sites*d.block → d.processors ≤ d.sites →
    d.entries ≤ d.teams*d.sites → Sizes d (f 64) (f 65) pp lp B →
    wordBound B < 2^w → (pub 0).val+70 < f 8 → f 8+7*d.candidates ≤ f 64 →
    f 8+7*d.candidates ≤ f 65 →
    ∃ es t, Runs pub macros program s m es t (publish m (pub 0).val (f 8) rows) ∧
      traceCost es ≤ setup.slots + (candidate.slots+19)*(8*(d.teams*d.sites)) + 8 ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus) ∧
      (∀ bits fs, TeamRAM.execute (program.program.fetch pub macros) ⟨0,s⟩ m bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices) := by
  intro d f pp lp rows ht hr hb htail hfields capacity sites entries sz wordRoom before privateRoom liveRoom
  have small : B ≤ wordBound B := by
    unfold wordBound
    nlinarith [Nat.zero_le (B^4),Nat.zero_le (B^3),Nat.zero_le (B^2)]
  have bound : d.stride < 2^w := sz.stride.trans_lt (small.trans_lt wordRoom)
  have room : f 8 + 7*d.candidates < 2^w :=
    privateRoom.trans_lt (sz.bases.1.trans_lt (small.trans_lt wordRoom))
  obtain ⟨es,t,run,ct⟩ := program_runs pub macros s m ht hr hb before bound room privateRoom liveRoom
    (candidates_fit sz htail hb wordRoom)
  have cost := d.candidates_le hb hfields capacity sites entries
  refine ⟨es,t,run,?_,run.unsigned_events (by decide),fun bits fs => ?_⟩
  · exact ct.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _) _)
  · rw [Code.execute_iff_runs (by decide : program.withoutAccept = true)]
    constructor
    · rintro ⟨⟨u,mu,r⟩,hbits⟩
      obtain ⟨rfl,_,_⟩ := r.unique_of_deterministic deterministic run
      exact ⟨rfl,hbits.symm⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨⟨t,_,run⟩,rfl⟩

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteCellCopiesScan

/-! # A unique joint field subtotal for every repeated site box

The prefix of the physical bank contains the original wires of every copy.
The suffix contains one binary word per scalar for the entire bottom bundle.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory.Copies

open Crossing CellSparse VPVNP.RAMSerialization
open scoped BigOperators Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0131 (idFacts)

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Fintype F]

/-- Decode the suffix of the physical bit bank at its subtotal addresses. -/
def claimBits (w : ℕ) (c : Fin (Fintype.card F) → Fin w → Bool) (j : ℕ) : Bool :=
  if hj : j < w*Fintype.card F then
    let vi := finProdFinEquiv.symm (⟨j,hj⟩ : Fin (w*Fintype.card F))
    c vi.2 vi.1
  else false

private theorem bank_claim {copies w : ℕ} (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) (v : Fin (Fintype.card F)) (i : Fin w) :
    bank N a x (claimBits w c) (claimAddress N copies w v i) = c v i := by
  simp only [bank,claimAddress,Nat.not_lt_of_ge (Nat.le_add_right ..),dite_false,Nat.add_sub_cancel_left,
    claimBits,(finProdFinEquiv (i,v)).isLt,dite_true,Fin.eta,Equiv.symm_apply_apply]

private theorem word_claim {copies w : ℕ} (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) (v : Fin (Fintype.card F)) :
    word (bank N a x (claimBits w c)) (List.ofFn (claimAddress N copies w v)) = ((wordBits w).symm (c v)).val := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · rw [word_digit _ _ _ (by simpa using hi)]
    simp only [List.getElem_ofFn,bank_claim]
    exact (congrFun ((wordBits w).apply_symm_apply (c v)) ⟨i,hi⟩).symm.trans (VPVNP.LiveHeader.testBit_wordBits _ _).symm
  · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w ≤ i)
    have hleft := word_bound (bank N a x (claimBits w c)) (List.ofFn (claimAddress N copies w v))
    rw [List.length_ofFn] at hleft
    rw [Nat.testBit_lt_two_pow (hleft.trans_le hpow),Nat.testBit_lt_two_pow (((wordBits w).symm (c v)).isLt.trans_le hpow)]

/-- A valid report contains the actual total across all copies, for every field element. -/
theorem counts_iff {copies : ℕ} (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    countsValid (bank N a x (claimBits w c)) (directory N sites table copies w).reportedCounts
      ((ids N sites table a x).map fun z => (false,some z)) ↔
      ∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val := by
  simp only [countsValid,(idFacts _).1,directory,List.length_ofFn]
  constructor
  · rintro ⟨_,h⟩ j
    have hj := h (Fin.cast (List.length_ofFn ..).symm j)
    simpa only [Fin.getElem_fin,List.getElem_ofFn,Fin.val_cast,word_claim] using hj
  · intro h
    refine ⟨?_,?_⟩
    · intro z hz
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
      exact Fin.isLt _
    · rintro ⟨v,hv⟩
      let j : Fin (List.ofFn fun i : Fin (Fintype.card F) => List.ofFn (claimAddress N copies w i)).length := ⟨v,hv⟩
      have hj := h (Fin.cast (List.length_ofFn ..) j)
      simpa only [j,Fin.cast_mk,Fin.getElem_fin,List.getElem_ofFn,word_claim] using hj

/-- The single joint report is uniquely forced, even when the visits select zero
entries or when the bundle is empty. -/
theorem unique_claims {copies : ℕ} (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (fits : copies * sites.length < 2^w) (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) :
    ∃! c : Fin (Fintype.card F) → Fin w → Bool,
      countsValid (bank N a x (claimBits w c)) (directory N sites table copies w).reportedCounts
        ((ids N sites table a x).map fun z => (false,some z)) := by
  let num (j : Fin (Fintype.card F)) : Fin (2^w) := ⟨(ids N sites table a x).count j.val,
    (List.count_le_length ..).trans_lt (by rwa [ids_length])⟩
  refine ⟨fun j => wordBits w (num j), (counts_iff ..).mpr (fun j => by simp [num]), ?_⟩
  intro c hc
  funext j
  apply (wordBits w).symm.injective
  apply Fin.ext
  simpa [num] using ((counts_iff ..).mp hc j).symm

/-- The field elements used by the physical subtotal scanner, indexed by their literal positions. -/
noncomputable def scalar (sites : List N.Site) (table : N.Tables F) (copies w : ℕ) :
    Fin (directory N sites table copies w).reportedCounts.length → F :=
  fun j => (Fintype.equivFin F).symm (Fin.cast (by simp [directory]) j)

variable [Field F]

/-- Apply the sparse directory validator and the concrete stack power scanner once
to the joint report for the whole bundle. -/
noncomputable def scan {copies : ℕ} (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) : F :=
  let B := directory N sites table copies w
  let b := bank N a x (claimBits w c)
  let counts := fun i : Fin B.reportedCounts.length => B.reportedCounts[i].map b
  (B.weight b : F) * FieldStack.productPaths (FieldPowers.program (scalar N sites table copies w))
    FieldPowers.factor (fun _ => 1) (1+∑ i, (2*(counts i).length+2)) (.visit (Fin.last _)) counts

/-- At an arbitrary tuple, the scanner returns the full product precisely at the
passing report, and zero elsewhere. -/
theorem scan_claims {copies : ℕ} (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    scan N sites table w a x c =
      if (∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val) then
        ∏ i : Fin copies, (sites.map (N.read table (a i) (x i))).prod else 0 := by
  unfold scan
  rw [FieldPowers.cell_weight,observations]
  let B := directory N sites table copies w
  let b := bank N a x (claimBits w c)
  have hbox : ∀ r ∈ B.records, r.Valid B.boxes b := by simp [B,directory,Record.Valid]
  change (if (∀ r ∈ B.records, r.Valid B.boxes b) ∧ countsValid b B.reportedCounts _ then _ else 0) = _
  by_cases hc : ∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val
  · rw [ite_eq_left ⟨hbox,(counts_iff ..).mpr hc⟩,ite_eq_left hc,(idFacts _).1,(idFacts _).2,← entries_prod]
    simp only [Bool.false_eq_true,ite_false,one_mul,ids,List.map_map]
    have he (z : F) : FieldPowers.entry (scalar N sites table copies w) (Fintype.equivFin F z).val = z := by
      have hz : (Fintype.equivFin F z).val < (directory N sites table copies w).reportedCounts.length := by
        simpa only [directory,List.length_ofFn] using (Fintype.equivFin F z).isLt
      rw [FieldPowers.entry,dite_eq_left hz,scalar]
      apply (Fintype.equivFin F).injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext rfl
    simp [Function.comp_def,he]
  · rw [ite_eq_right (fun h => ((counts_iff ..).mp h.2 |> hc)),ite_eq_right hc]

/-- Logarithmically many bits per scalar suffice for the unique joint report.
The bank uses one stride per copy and a single collection of count words. -/
theorem sum_scan {copies : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) :
    let w := Nat.clog 2 (copies*sites.length+1)
    (∑ c, scan N sites table w a x c) = ∏ i : Fin copies, (sites.map (N.read table (a i) (x i))).prod := by
  intro w
  obtain ⟨c₀,h₀,unique⟩ := unique_claims N sites table w (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)) a x
  let good (c : Fin (Fintype.card F) → Fin w → Bool) := ∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val
  have eqc c : good c ↔ c = c₀ := ⟨fun h => unique c ((counts_iff ..).mpr h),fun h => h ▸ (counts_iff ..).mp h₀⟩
  have eqv c : scan N sites table w a x c = if c = c₀ then ∏ i : Fin copies, (sites.map (N.read table (a i) (x i))).prod else 0 := by
    simpa only [← eqc] using scan_claims N sites table w a x c
  simp [eqv]

end FieldDirectory.Copies

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSuppliedOffsetPhysical

/-! # The supplied offsets at true crossing ends and grouped ports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SuppliedOffsets

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical CellAddressViews ParseBatchSort
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0105 (srcKey dstKey portKey)
open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include h fit

/-- Source-relative address plus lane is the true supplied wire index in the source's cell. -/
theorem source_lane (e : N.CrossingEdge cell) (i : Fin (N.width e.val)) :
    let c := cell (N.src e.val)
    value (fun j => (frame F).eval x (.inl (.inl (.inl (edgeID e.val))),j))+i.val =
      (suppliedOrdinal N cell c edgeID portID (.inl ⟨e,.inl rfl⟩) i).val := by
  intro c
  rw [endpoint_value F x _ c (srcKey N cell aux siteID edgeID portID F h _)]
  let zero : Fin (N.width e.val) := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  have eq := source_slot N cell aux siteID edgeID portID F h fit e zero
  change suppliedSlot F x c _ 0 = _ at eq
  rw [eq]
  rfl

/-- Destination-relative address plus lane is the true supplied wire index in its own cell. -/
theorem dest_lane (e : N.CrossingEdge cell) (i : Fin (N.width e.val)) :
    let c := cell (N.dst e.val)
    value (fun j => (frame F).eval x (.inl (.inl (.inr (edgeID e.val))),j))+i.val =
      (suppliedOrdinal N cell c edgeID portID (.inl ⟨e,.inr rfl⟩) i).val := by
  intro c
  rw [endpoint_value F x _ c (dstKey N cell aux siteID edgeID portID F h _)]
  let zero : Fin (N.width e.val) := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  have eq := dest_slot N cell aux siteID edgeID portID F h fit e zero
  change suppliedSlot F x c _ 0 = _ at eq
  rw [eq]
  rfl

/-- The slot at an external port is its typed bank prefix even when its width is zero. -/
theorem port_base (p : P) :
    let c := cell (N.attach p)
    value (fun j => (frame F).eval x (.inl (.inr (portID p)),j)) =
      CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (.inr ⟨p,rfl⟩) := by
  intro c
  rw [endpoint_value F x _ c (portKey N cell aux siteID edgeID portID F h _),suppliedSlot,
    port_value N cell aux siteID edgeID portID F h fit,marker_value N cell aux siteID edgeID portID F h fit]
  simp [portBase,externalBase,c]
  unfold CellSlabs.start
  congr 2; exact Subsingleton.elim _ _

/-- The output consumed by the private-description prefix pass is the real complete
size of the supplied bank in the chosen cell. -/
theorem cell_size (c : Fin C) :
    value (fun j => (frame F).eval x (.inr c,j)) = suppliedSize N cell c := by
  rw [size_value F x c,marker_value N cell aux siteID edgeID portID F h fit,
    marker_value N cell aux siteID edgeID portID F h fit]
  simp

end Packing.SuppliedOffsets

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PrivatePlacementAddressed

/-! # The populated native frame supplies the separated cell-bank placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.PrivateBank

open Function RoutingISA
open scoped Classical

/-- The first placement table is the actual output of the per-cell native prefix
pass. Its second word follows the entire supplied-input region. The live placement
table stays verbatim in the protected suffix and addresses the supplied words. -/
def ofNativeImage {d : Layout} {w cells M : ℕ} {A : Type*} [Fintype A]
    (supplyCell : A → Fin cells) (id : A ↪ Fin M) (width : A → ℕ)
    (oldCell : Fin d.entries → Fin cells) (live : (Fin d.teams × Fin d.sites) ↪ A)
    (liveWidth : ∀ k, width (live k) = d.block)
    (l : PrivatePlacement.Layout) (before after : ℕ → ℕ)
    (image : l.Image before l.entries after) (fit : l.Fits w before)
    (entries : l.entries = d.entries) (desc : l.desc = d.description)
    (owners : ∀ j : Fin d.entries, l.owner before j.val = (oldCell j).val)
    (counts : ∀ c : Fin cells, before (l.supplied+c.val)+l.gap = DataSlabs.size supplyCell width c)
    (liveBase : ℕ) (separateRaw : l.raw+2*l.entries ≤ liveBase)
    (separateCounters : l.scratch+l.cells ≤ liveBase)
    (liveRows : ∀ k : Fin d.teams × Fin d.sites, ISA.placement before liveBase (k.1.val*d.sites+k.2.val) =
      ((supplyCell (live k)).val, DataSlabs.base supplyCell (id.trans Fin.valEmbedding) width (live k))) :
    BankPlacement d (ISA.placement after l.raw) (ISA.placement after liveBase) (A ⊕ Fin d.entries)
      (Sum.elim supplyCell oldCell) (numbered id) (Sum.elim width fun _ => d.description) := by
  apply placement supplyCell id width _ _ oldCell (l.owner before) owners live liveWidth
  · intro j
    have hj : j.val < l.entries := by simpa only [entries] using j.isLt
    have first := image.owner_eq fit hj
    have second := image.slots j.val hj
    simp only [owners j,counts,desc] at second
    exact Prod.ext (by simpa only [ISA.placement,Nat.mul_comm j.val 2] using first.trans (owners j))
      (by simpa only [ISA.placement,Nat.mul_comm j.val 2] using second)
  · intro k
    have unchanged (x : ℕ) (hx : liveBase ≤ x) : after x = before x :=
      image.outside x (fun j hj => by omega) (Or.inr (separateCounters.trans hx))
    rw [← liveRows k]
    apply Prod.ext
    · exact unchanged _ (Nat.le_add_right ..)
    · exact unchanged _ (by omega)

end Packing.Directory.PrivateBank

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAOffsetPass

/-! # Certified native construction of the complete partner-offset table

The body computes the row-major address, stores the current prefix, executes
the scheduled-length quotient, checks the next prefix, and advances the cursor.
The three counted loops then construct the two output tables in cubic time.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {l : TableLayout} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

private theorem triple_calc (s : Bank w) (m : Memory w) (h : l.ready (.ofWords s m))
    (al : l.Allocated w) {u v j : ℕ} (hu : u < l.teams) (hv : v < l.teams) (hj : j < l.teams)
    (h21 : readings s 21 = u) (h22 : readings s 22 = v) (h23 : readings s 23 = j) :
    BoundedRun pub macros (tripleAddress 24 21 22 23 3 9) s m (tripleAddress 24 21 22 23 3 9).slots
      (fun z => z.reg 24 = tripleIndex l.offsets l.teams u v j ∧
        (∀ i : Reg, i.val < 24 → z.reg i = readings s i) ∧ z.mem = readings m) := by
  let c := tripleAddress 24 21 22 23 3 9
  have h3 : readings s 3 = l.teams := h 3 (by decide)
  have h9 : readings s 9 = l.offsets := h 9 (by decide)
  have hbound := al.address (offset_contains hu hv hj)
  change (u*l.teams+v)*l.teams+j+l.offsets < 2^w at hbound
  have hsquare : u*l.teams+v < 2^w := (pairKey_bound hu hv).trans al.square
  have safe : c.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [c, tripleAddress, Code.block, Code.evalNat, Code.safeReadOnly,
      addressOpFits, addressOp, h3,h9,h21,h22,h23]
    omega
  obtain ⟨es,t,r,ht,he⟩ := c.runReadOnly pub macros m s safe
  refine ⟨es,t,m,r,ht,?_,fun i hi => (congrFun he i).trans (c.evalNat_protected _ _ _
    (lo := 24) (by decide) i hi),rfl⟩
  change readings t 24 = _
  rw [he]
  simp (config := {decide := true}) [c,tripleAddress,tripleIndex,Code.block,Code.evalNat,addressOp,
    h3,h9,h21,h22,h23]

private def partnerTail : Code := .block [
  .binary .add 29 20 28, .ifLt 29 20 .reject .nop, .copy 20 29, .binary .add 23 23 1]

private theorem partnerTail_run (s : Bank w) (m : Memory w) (h : l.ready (.ofWords s m))
    {u v j pre len : ℕ} (hj : j < l.teams) (al : l.Allocated w)
    (h20 : readings s 20 = pre) (h21 : readings s 21 = u) (h22 : readings s 22 = v)
    (h23 : readings s 23 = j) (h28 : readings s 28 = len) (hfits : pre+len < 2^w) :
    BoundedRun pub macros partnerTail s m partnerTail.slots (fun z =>
      l.ready z ∧ z.reg 21 = u ∧ z.reg 22 = v ∧ z.reg 23 = j+1 ∧ z.reg 20 = pre+len ∧
        z.mem = readings m) := by
  have h1 : readings s 1 = 1 := h 1 (by decide)
  have hfitj := lt_of_le_of_lt (show j+1 ≤ l.teams from hj) al.teamsFit
  have safe : partnerTail.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [partnerTail,Code.block,Code.safeReadOnly,Code.evalNat,
      addressOpFits,addressOp,h20,h23,h28,h1,hfits,hfitj]
  obtain ⟨es,t,r,ht,he⟩ := partnerTail.runReadOnly pub macros m s safe
  refine ⟨es,t,m,r,ht,?_,?_,?_,?_,?_,rfl⟩
  · intro i hi
    exact (congrFun he i).trans ((partnerTail.evalNat_protected _ _ _
      (lo := 13) (by decide) i (by omega)).trans (h i hi))
  all_goals change readings t _ = _
  all_goals rw [he]
  all_goals simp (config := {decide := true}) [partnerTail,Code.block,Code.evalNat,addressOp,
    h20,h21,h22,h23,h28,h1]

/-- The exact native triple-address store and prefix update for one partner. -/
theorem tabulatePartner_kernel (row : ℕ → TableRow) (al : l.Allocated w) (fit : l.RowsFit w row) :
    PartnerKernel l row pub macros := by
  intro u v j hu hv hj s m h hw h21 h22 h23 h20
  let off := tripleIndex l.offsets l.teams u v j
  let pre := l.legPrefix row u v j
  let len := l.partnerLength row u v j
  have hn : l.legPrefix row u v (j+1) = pre+len := Finset.sum_range_succ ..
  have hfit : pre+len < 2^w := by
    rw [← hn]
    exact ((l.legPrefix_mono row u v hj).trans (l.legPrefix_le_sum row hu v)).trans_lt fit.widths
  apply (triple_calc pub macros s m h al hu hv hj h21 h22 h23).seq
  rintro t mt ⟨haddr,hkeep,hm⟩
  change readings t 24 = off at haddr
  change readings mt = readings m at hm
  have hr : l.ready (.ofWords t mt) := fun i hi => (hkeep i (by omega)).trans (h i hi)
  have t21 := (hkeep 21 (by decide)).trans h21
  have t22 := (hkeep 22 (by decide)).trans h22
  have t23 := (hkeep 23 (by decide)).trans h23
  have t20 := (hkeep 20 (by decide)).trans h20
  change readings t 20 = pre at t20
  apply ((Code.store 24 20).runFixed pub macros t mt trivial).seq
  intro t' mt' he
  have bank : readings t' = readings t := congrArg NatState.reg he
  have mem : readings mt' = Function.update (readings m) off pre := by
    have hmem := congrArg NatState.mem he
    change readings mt' = Function.update (readings mt) (readings t 24) (readings t 20) at hmem
    exact hmem.trans (by rw [hm,haddr,t20])
  have hw' (i : ℕ) (hi : i < l.teams^2) : readings mt' (l.widths+i) = l.pairWidth row l.count i := by
    have hne : l.widths+i ≠ off := fun eq => al.separate .offsets .widths off (by decide)
      (offset_contains hu hv hj) (eq ▸ l.contains_offset (a := .widths) hi)
    rw [mem, Function.update_of_ne hne, hw i hi]
  have hr' : l.ready (.ofWords t' mt') := fun i hi => (congrFun bank i).trans (hr i hi)
  obtain ⟨es,t'',r,cost,hr'',hlen,keep⟩ := scheduledLengthWord_run l row pub macros t' mt'
    al fit hr' hu hv hj ((congrFun bank 21).trans t21) ((congrFun bank 22).trans t22)
    ((congrFun bank 23).trans t23) hw'
  obtain ⟨fs,z,mz,tail,tc,hrz,rz21,rz22,rz23,rz20,mz'⟩ :=
    partnerTail_run pub macros t'' mt' hr'' hj al
      ((keep 20 (by decide)).trans ((congrFun bank 20).trans t20))
      ((keep 21 (by decide)).trans ((congrFun bank 21).trans t21))
      ((keep 22 (by decide)).trans ((congrFun bank 22).trans t22))
      ((keep 23 (by decide)).trans ((congrFun bank 23).trans t23)) hlen hfit
  refine ⟨_,z,mz,r.seq tail,?_,hrz,rz21,rz22,rz23,rz20.trans hn.symm,mz'.trans mem⟩
  exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cost tc)

/-- The native offset pass computes all partner prefixes and oriented totals in
at most `128*(teams+1)^3` ticks, preserving every address outside the two arrays. -/
theorem offsetPass_image (l : TableLayout) (row : ℕ → TableRow) (s : Bank w) (m : Memory w)
    (al : l.Allocated w) (fit : l.RowsFit w row) (hr : l.ready (.ofWords s m))
    (hw : ∀ i < l.teams^2, readings m (l.widths+i) = l.pairWidth row l.count i) :
    BoundedRun pub macros offsetPass s m (128*(l.teams+1)^3) (fun z =>
      l.ready z ∧ (∀ u < l.teams, ∀ v < l.teams, ∀ j < l.teams,
        z.mem (tripleIndex l.offsets l.teams u v j) = l.legPrefix row u v j) ∧
      (∀ u < l.teams, ∀ v < l.teams,
        z.mem (pairIndex l.used l.teams u v) = l.legPrefix row u v l.teams) ∧
      ∀ i, ¬l.contains .offsets i → ¬l.contains .used i → z.mem i = readings m i) :=
  offsetPass_of_partnerKernel s m al hr hw (tabulatePartner_kernel pub macros row al fit)

end RoutingISA

end BorderVNP
end Computability
end OAI

end
