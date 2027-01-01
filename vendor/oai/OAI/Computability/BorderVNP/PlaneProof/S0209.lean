module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0200
public import OAI.Computability.BorderVNP.PlaneProof.S0051
public import OAI.Computability.BorderVNP.PlaneProof.S0201
public import OAI.Computability.BorderVNP.PlaneProof.S0175
public import OAI.Computability.BorderVNP.PlaneProof.S0183
public import OAI.Computability.BorderVNP.PlaneProof.S0013
public import OAI.Computability.BorderVNP.PlaneProof.S0075
public import OAI.Computability.BorderVNP.PlaneProof.S0157
public import OAI.Computability.BorderVNP.PlaneProof.S0149
public import OAI.Computability.BorderVNP.PlaneProof.S0158
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0202

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyMaterialize

/-! # Native materialization of assignment-dependent tally records

The public description of a record contains a coordinate base, an address of a
coordinate offset, a half-open vector of bit addresses, and an address of a shift.
The offset and shift words can be delivered fields of the selected batch. Digits come
from the verified cell report or from a packet's actual assignment. Only the output
pair contains the resulting coordinate and the shifted value.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyMaterialize

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM DiagonalTallyGather

/-- One physical operand with the mathematical values witnessed by the delivered
words and the assignments at its named bit addresses. -/
structure Operand where
  /-- Fixed part of the coordinate, such as the number of parameter coordinates. -/
  base : ℕ
  /-- Address of the coordinate offset supplied by a record or packet. -/
  offsetAddr : ℕ
  /-- Actual value of the offset at that address. -/
  offset : ℕ
  /-- First word of the public vector of digit addresses. -/
  digitsAddr : ℕ
  /-- Raw bit addresses and actual values, highest significance first. -/
  digits : List (ℕ × Bool)
  /-- Address of the binary place in the delivered unary descriptor, or a zero word. -/
  placeAddr : ℕ
  /-- Actual value of that delivered place. -/
  place : ℕ

/-- Coordinate and increment of an instantiated native record. -/
def Operand.pair (o : Operand) : ℕ × ℕ :=
  (o.base+o.offset, readDigits 0 (o.digits.map Prod.snd) * 2^o.place)

variable {w : ℕ}

/-- Both words read by each indirect bit probe have the designated values. -/
def digitRefsAt (m : Memory w) : ℕ → List (ℕ × Bool) → Prop
  | _, [] => True
  | p, (a,b)::xs => (m p).val = a ∧ (m a).val = b.toNat ∧ digitRefsAt m (p+1) xs

/-- Physical five-word descriptor and the data reached by its pointers. -/
def Operand.resident (o : Operand) (m : Memory w) (p : ℕ) : Prop :=
  (m p).val = o.base ∧ (m (p+1)).val = o.offsetAddr ∧ (m o.offsetAddr).val = o.offset ∧
  (m (p+2)).val = o.digitsAddr ∧ (m (p+3)).val = o.digitsAddr+o.digits.length ∧
  (m (p+4)).val = o.placeAddr ∧ (m o.placeAddr).val = o.place ∧
  digitRefsAt m o.digitsAddr o.digits

/-- Exact natural output in the machine word, including its place computation. -/
def Operand.fits (o : Operand) (w : ℕ) : Prop :=
  o.pair.1 < 2^w ∧ o.place < w ∧ o.pair.2 < 2^w

/-- Load all five fields, gather the dynamic coordinate offset and shift, and advance
the public descriptor cursor by one row. -/
def loadOperand : Code := .block [
  .load 48 40, .binary .add 40 40 63, .load 56 40, .load 56 56, .binary .add 48 48 56,
  .binary .add 40 40 63, .load 50 40, .binary .add 40 40 63, .load 52 40,
  .binary .add 40 40 63, .load 49 40, .load 49 49, .binary .add 40 40 63, .constant 55 0]

/-- Write the coordinate and its shifted increment to adjacent output words. -/
def emitPair : Code := .block [.binary .shiftLeft 55 55 49, .store 42 48,
  .binary .add 42 42 63, .store 42 55, .binary .add 42 42 63]

/-- Process one physical descriptor into the scatter routine's exact wire format. -/
def body : Code := .seq loadOperand (.seq DiagonalTallyGather.gather emitPair)

/-- The descriptor region is in registers 40 and 41. Register 42 addresses the first
output word. The cursor advances by five input words and two output words per record. -/
def loop : Code := .whileLt 40 41 body

/-- Load the input descriptor pointer from slot 44, the number of records from 35, and
the destination array from 34. This table does not depend on the parsed batch. -/
def setup : Code := .block [readFrame 40 60 61 44,
  readFrame 41 60 61 35, readFrame 42 60 61 34,
  .constant 63 1, .constant 57 5, .binary .mul 41 41 57, .binary .add 41 40 41]

/-- The entry after private calls and before the native tally's scatter loop. -/
def materialize : Code := .seq setup loop

/-- Registers maintained at the start of each outer iteration. -/
def ready (s : Bank w) (p stop dst : ℕ) : Prop :=
  (s 40).val = p ∧ (s 41).val = stop ∧ (s 42).val = dst ∧ (s 63).val = 1

/-- Physical memory after a single generated scatter record. -/
def storePair (m : Memory w) (p : ℕ) (r : ℕ × ℕ) : Memory w :=
  Function.update (Function.update m p (word w r.1)) (p+1) (word w r.2)

private theorem digitsAt_of_refsAt (m : Memory w) (p : ℕ) (xs : List (ℕ × Bool))
    (h : digitRefsAt m p xs) : DigitsAt m p (xs.map Prod.snd) := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    exact ⟨by rw [h.1]; exact h.2.1, ih _ h.2.2⟩

set_option maxRecDepth 4000 in
private theorem load_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (o : Operand) (p stop dst : ℕ) (hs : ready s p stop dst)
    (hr : o.resident m p) (hptr : p+5 < 2^w) (hf : o.fits w) :
    ∃ es t, Runs pub mac loadOperand s m es t m ∧ traceCost es ≤ loadOperand.slots ∧
      ready t (p+5) stop dst ∧ (t 48).val = o.pair.1 ∧ (t 49).val = o.place ∧
      (t 50).val = o.digitsAddr ∧ (t 52).val = o.digitsAddr+o.digits.length ∧ (t 55).val = 0 := by
  obtain ⟨h40,h41,h42,h63⟩ := hs
  obtain ⟨hbase,hOffsetAddr,hOffset,hDigits,hDigitsEnd,hPlaceAddr,hPlace,_⟩ := hr
  have hcoord : o.base+o.offset < 2^w := hf.1
  have safe : loadOperand.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [loadOperand,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,
      addressOpFits,addressOp,readings,h40,h63,hbase,hOffsetAddr,hOffset,hcoord]
    omega
  obtain ⟨es,t,r,hc,ht⟩ := Code.runReadOnly loadOperand pub mac m s safe
  refine ⟨es,t,r,hc,?_⟩
  change (readings t 40 = _ ∧ readings t 41 = _ ∧ readings t 42 = _ ∧ readings t 63 = _) ∧
    readings t 48 = _ ∧ readings t 49 = _ ∧ readings t 50 = _ ∧ readings t 52 = _ ∧ readings t 55 = _
  rw [ht]
  simp [loadOperand,Code.block,Code.evalNat,Function.update,addressOp,readings,h40,h41,h42,h63,
    hbase,hOffsetAddr,hOffset,hDigits,hDigitsEnd,hPlaceAddr,hPlace,Operand.pair]

private theorem emit_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (o : Operand) (p stop dst : ℕ) (hs : ready s p stop dst)
    (hcoord : (s 48).val = o.pair.1) (hplace : (s 49).val = o.place)
    (hval : (s 55).val = readDigits 0 (o.digits.map Prod.snd))
    (hdst : dst+2 < 2^w) (hf : o.fits w) :
    ∃ es t, Runs pub mac emitPair s m es t (storePair m dst o.pair) ∧ traceCost es = 5 ∧
      ready t p stop (dst+2) := by
  obtain ⟨h40,h41,h42,h63⟩ := hs
  have h48 : s 48 = word w o.pair.1 := Fin.ext (hcoord.trans (word_val _ _ hf.1).symm)
  have shift : BinaryOp.shiftLeft.eval (s 55) (s 49) = word w o.pair.2 := by
    simp [BinaryOp.eval,hplace,hf.2.1,Nat.shiftLeft_eq,hval,Operand.pair,word]
  have hd1 : (s 42+s 63).val = dst+1 := by rw [Fin.val_add,h42,h63,Nat.mod_eq_of_lt (by omega)]
  have hd2 : (s 42+s 63+s 63).val = dst+2 := by rw [Fin.val_add,hd1,h63,Nat.mod_eq_of_lt (by omega)]
  let e := effect false s m emitPair
  have r := effect_runs pub mac false s m emitPair (by decide)
  change Runs pub mac emitPair s m e.trace e.bank e.mem at r
  have hm : e.mem = storePair m dst o.pair := by
    change Function.update (Function.update m (s 42).val (s 48)) (s 42+s 63).val
      (BinaryOp.shiftLeft.eval (s 55) (s 49)) = storePair m dst o.pair
    rw [h42,h48,hd1,shift]
    rfl
  rw [hm] at r
  refine ⟨_,_,r,?_,?_⟩
  · rw [DiagonalTallyRAM.ordinary_cost (by decide) r]; rfl
  · simp [ready,e,emitPair,Code.block,effect,Function.update,BinaryOp.eval,h40,h41,h63,hd2]

/-- One materialized record has the exact integer coordinate and increment from
the delivered words and private bits. -/
theorem body_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (o : Operand) (p stop dst : ℕ) (hs : ready s p stop dst)
    (hr : o.resident m p) (hf : o.fits w) (hptr : p+5 < 2^w) (hdst : dst+2 < 2^w) :
    ∃ es t, Runs pub mac body s m es t (storePair m dst o.pair) ∧
      traceCost es ≤ 20+8*o.digits.length ∧ ready t (p+5) stop (dst+2) := by
  obtain ⟨a,t,ra,ha,rt,t48,t49,t50,t52,t55⟩ := load_runs pub mac s m o p stop dst hs hr hptr hf
  have hv : readDigits 0 (o.digits.map Prod.snd) < 2^w := by
    apply lt_of_le_of_lt _ hf.2.2
    apply Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  obtain ⟨b,u,rb,hb,_,u55,pr⟩ := gather_runs pub mac t m (o.digits.map Prod.snd)
    o.digitsAddr 0 _ t50 t55 t52 rt.2.2.2 (by simp) (digitsAt_of_refsAt m _ _ hr.2.2.2.2.2.2.2) hv
  have ru : ready u (p+5) stop dst := by
    simpa only [ready,pr 40 (by decide) (by decide) (by decide),
      pr 41 (by decide) (by decide) (by decide),pr 42 (by decide) (by decide) (by decide),
      pr 63 (by decide) (by decide) (by decide)] using rt
  obtain ⟨c,z,rc,hc,rz⟩ := emit_runs pub mac u m o _ stop dst ru
    ((congrArg Fin.val (pr 48 (by decide) (by decide) (by decide))).trans t48)
    ((congrArg Fin.val (pr 49 (by decide) (by decide) (by decide))).trans t49) u55 hdst hf
  refine ⟨_,z,ra.seq (rb.seq rc),?_,rz⟩
  unfold traceCost
  simp only [VPVNP.RAMBuckets.cost_append]
  change traceCost a+(traceCost b+traceCost c) ≤ _
  simp only [List.length_map] at hb
  have hl : loadOperand.slots = 14 := by decide
  omega

end DiagonalTallyMaterialize

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATransmissionTicks

/-! # Native cost of copying or checking assigned transmission bits

A team scans every public row once. An interval contributes per-bit work only
when the team is an endpoint. This includes co-located shared intervals whose
bits are guessed once, and co-located data copied directly to their cells.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Finset

variable {w : ℕ}

/-- The payload work of any active mode costs at most 107 native ticks per
bit, including its cursor and loop guard. -/
theorem Range.teamCost_le_roleBits (r : Range w) (self : Word w) :
    r.teamCost self ≤ 107*(if self = r.teamA ∨ self = r.teamB then r.width.val else 0) := by
  by_cases h : self = r.teamA ∨ self = r.teamB
  · rw [ite_eq_left h]
    unfold Range.teamCost
    cases r.selected self with
    | none => simp
    | some role =>
      cases role with
      | none => simp [payloadCost]
      | some mode =>
        change r.width.val*(mode.bitCode.slots+2) ≤ 107*r.width.val
        rw [Nat.mul_comm 107]
        exact Nat.mul_le_mul_left _ (by cases mode <;> decide)
  · obtain ⟨ha,hb⟩ := not_or.mp h
    simp [Range.teamCost,Range.selected,decision,Decision.role,Range.bank,ha,hb,payloadCost]
    split <;> (try split) <;> rfl

/-- Bit charge on the sending and receiving ends can be bounded by the four
actual counters used in the cube allocation. Co-located intervals are charged
at most twice in the upper bound. -/
theorem sum_teamCost_le {N R : ℕ} (rows : ℕ → Range w) (self : Word w) (u : Fin R)
    (src dst : Fin N → Fin R) (data : Fin N → Bool)
    (ends : ∀ i : Fin N, (self = (rows i).teamA ↔ src i = u) ∧
      (self = (rows i).teamB ↔ dst i = u)) :
    ∑ i ∈ range N, (rows i).teamCost self ≤
      107*(Routing.teamBits src (fun i ↦ (rows i).width.val) (!data ·) u +
        Routing.teamBits dst (fun i ↦ (rows i).width.val) (!data ·) u +
        Routing.teamBits dst (fun i ↦ (rows i).width.val) data u +
        Routing.teamBits src (fun i ↦ (rows i).width.val) data u) := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Routing.teamBits, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  apply ((rows i).teamCost_le_roleBits self).trans
  simp only [(ends i).1,(ends i).2]
  apply Nat.mul_le_mul_left
  by_cases ha : src i = u <;> by_cases hb : dst i = u <;> cases data i <;> simp [ha,hb]

/-- With the allocated shared and incoming data widths and the literal-source
budget of §7, the concrete bound for the entire native transmission pass
is linear in the public descriptor count and the exterior budget. -/
theorem eventually_transmitTicks {ξ α : ℝ} (gap : ξ < α/3) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (r N R : ℕ) (rows : ℕ → Range w) (self : Word w) (u : Fin R)
      (src dst : Fin N → Fin R) (data : Fin N → Bool),
      (∀ i : Fin N, (self = (rows i).teamA ↔ src i = u) ∧ (self = (rows i).teamB ↔ dst i = u)) →
      256*(Routing.teamBits src (fun i ↦ (rows i).width.val) (!data ·) u +
        Routing.teamBits dst (fun i ↦ (rows i).width.val) (!data ·) u +
        Routing.teamBits dst (fun i ↦ (rows i).width.val) data u) ≤ TeamScales.exterior ξ r n →
      Routing.teamBits src (fun i ↦ (rows i).width.val) data u ≤ 3*r*TeamScales.literal α n →
      setup.slots+(20+decision.depth)*N+(∑ i ∈ range N, (rows i).teamCost self)+1 ≤
        24*(N+1)+TeamScales.exterior ξ r n := by
  filter_upwards [TeamScales.eventually_literals_le gap 768] with n hn
  intro r N R rows self u src dst data ends assigned outgoing
  have large := hn r
  have outer : 256*Routing.teamBits src (fun i ↦ (rows i).width.val) data u ≤
      TeamScales.exterior ξ r n := by
    have h := Nat.mul_le_mul_left 256 outgoing
    have eq : 256*(3*r*TeamScales.literal α n) = 768*r*TeamScales.literal α n := by ring
    exact (h.trans_eq eq).trans large
  have cost := sum_teamCost_le rows self u src dst data ends
  change 19+24*N+(∑ i ∈ range N, (rows i).teamCost self)+1 ≤ _
  omega

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeUnitWiring

/-! # The unit column on actual wired inputs

All teams inspect their incident blocks in the single exterior assignment. Their product
therefore has only one surviving exterior assignment. Its contribution is the standard
basis column selected by the stored distinguished pin.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped BigOperators Classical

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- One team's unit test on the original exterior assignment and the live pin. -/
def LocalUnit (u : Fin (R+1)) (pin advised : Fin d → Bool) (ext : Exterior R r link → Bool) : Prop :=
  (∀ v : Fin (R+1), ∀ hv : u ≠ v, ∀ a : Fin r, ∀ b : Fin link, ext (blockOf u v hv,a,b) = false) ∧
    (u = 0 → pin = advised)

/-- All local tests refer to the same exterior wires and the same distinguished column. -/
theorem forall_localUnit (pin advised : Fin d → Bool) (ext : Exterior R r link → Bool) :
    (∀ u, LocalUnit u pin advised ext) ↔ ext = (fun _ => false) ∧ pin = advised := by
  constructor
  · intro h
    refine ⟨?_,(h 0).2 rfl⟩
    funext i
    obtain ⟨⟨⟨u,v⟩,lt⟩,a,b⟩ := i
    simpa only [blockOf, dite_eq_left lt] using (h u).1 v lt.ne a b
  · rintro ⟨rfl,rfl⟩ u
    exact ⟨fun _ _ _ _ => rfl,fun _ => rfl⟩

/-- Contracting the exact zero-one contributions over all exterior wires gives the
distinguished unit column, including the case of a zero-bit live pin. -/
theorem unit_column (pin advised : Fin d → Bool) :
    (∑ ext : Exterior R r link → Bool, ∏ u : Fin (R+1), if LocalUnit u pin advised ext then (1 : ℤ) else 0) =
      if pin = advised then 1 else 0 := by
  simp_rw [Fintype.prod_boole,forall_localUnit]
  by_cases eq : pin = advised <;> simp [eq,Finset.sum_ite_eq']

variable (G : Wiring R r t d link inner n Edge)

/-- On actual processor fields, the combined native unit test sees exactly the shared
incident wires and the advised pin. The two endpoint orders of a block share its bits. -/
theorem Wiring.unitTest_iff (u : Fin (R+1)) (pin advised : Fin d → Bool) (ext : Exterior R r link → Bool)
    (header dst ibase hbase starbase : ℕ) (m : Memory w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (reference : ∀ i : Fin d, m (starbase+i.val) = TeamTapeInputEmit.word w (advised i).toNat)
    (hw : 0 < w) (room : d ≤ r*(G.program.length+t)) :
    UnitTest (G.transferFrame u header dst) (G.pinLayout u ibase hbase starbase) m ↔ LocalUnit u pin advised ext := by
  refine and_congr ?_ (G.identityMatches_iff u pin advised ext ibase hbase starbase m physical reference
    (Nat.one_lt_pow hw.ne' (by decide)) room)
  let f := G.transferFrame u header dst
  have read (v : Fin (R+1)) (hd : u ≠ v) (pos : Fin (r*link)) :
      readings m (f.addr v pos.val) = (ext (blockOf u v hd,finProdFinEquiv.symm pos)).toNat :=
    G.read_exterior_val hw u v hd pin ext ibase hbase starbase m physical pos
  constructor
  · intro zero v hd a b
    let pos := finProdFinEquiv (a,b)
    have cap : pos.val < f.capacity := by simp [f,Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm]
    have z := zero v.val v.isLt (fun e => hd (Fin.ext e.symm)) pos.val (Nat.zero_le _) cap
    change readings m (f.addr v pos.val) = 0 at z
    rw [read v hd pos,show finProdFinEquiv.symm pos = (a,b) from finProdFinEquiv.symm_apply_apply _] at z
    cases h : ext (blockOf u v hd,a,b) <;> simp_all
  · intro zero v hv hd j _ hj
    let v' : Fin (R+1) := ⟨v,hv⟩
    have ne : u ≠ v' := fun eq => hd (congrArg Fin.val eq.symm)
    let pos : Fin (r*link) := ⟨j,by simpa [Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm] using hj⟩
    change readings m (f.addr v' pos.val) = 0
    rw [read v' ne pos,show ext (blockOf u v' ne,finProdFinEquiv.symm pos) = false from zero _ ne _ _]
    rfl

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyPacketDigits

/-!
# Digit order in the fixed cube table

For a selected cube term and vertex the row bits are exactly the two kinds of demand
half-edges followed by the two kinds of incident supply half-edges. A fixed enumeration
of this finite digit type works for every packet using the cube identity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Tally

open Crossing VPVNP.MotifBase VPVNP.RAMSerialization

/-- A single bit at an outgoing or incoming half-edge. -/
abbrev HalfBit {I V : Type} (src dst : I → V) (width : I → ℕ) (v : V) :=
  (Σ e : {e : I // src e = v}, Fin (width e.val)) ⊕
    (Σ e : {e : I // dst e = v}, Fin (width e.val))

/-- All local integer words at a vertex are encoded by their actual incidence digits. -/
def halfBits {I V : Type} (src dst : I → V) (width : I → ℕ) (v : V) :
    PortWords src dst width v ≃ (HalfBit src dst width v → Bool) where
  toFun z := Sum.elim
    (fun i => wordBits _ (z.1 i.1.val i.1.property.symm) i.2)
    (fun i => wordBits _ (z.2 i.1.val i.1.property.symm) i.2)
  invFun bits := (fun e he => (wordBits _).symm fun j => bits (.inl ⟨⟨e,he.symm⟩,j⟩),
    fun e he => (wordBits _).symm fun j => bits (.inr ⟨⟨e,he.symm⟩,j⟩))
  left_inv z := by
    apply Prod.ext <;> funext e he
    · exact (wordBits (width e)).symm_apply_apply (z.1 e he)
    · exact (wordBits (width e)).symm_apply_apply (z.2 e he)
  right_inv x := by
    funext i
    cases i with
    | inl i | inr i => simp

variable {n b h K s D : ℕ}

/-- The demand and supply data in one cube table row. -/
abbrev Row (u : Selector n K h) (v : Vertex (n+1)) :=
  DemandBasis n b h v × SupplyBasis s u v

/-- Individual bit positions in one row of the fixed table, including both ends
of any incident edge and every available digit of that end's word. -/
abbrev RowBit (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) :=
  HalfBit (@start n) (@stop n) (fun _ => h*b) v ⊕
    HalfBit Prod.fst head (payload (onEdge s) u.2) v

/-- The old demands and selected supplies determine and are determined by the native bits. -/
def rowBits (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) :
    Row (b := b) (s := s) u v ≃ (RowBit u v b s → Bool) :=
  ((halfBits (@start n) (@stop n) (fun _ => h*b) v).prodCongr
    (halfBits Prod.fst head (payload (onEdge s) u.2) v)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _).symm

/-- The particular row supplied by the external words and shared incident edge assignments
of an individual packet. -/
def packetRow (D b s : ℕ) (u : Selector n K h) (v : Vertex (n+1))
    (y : (i : {e : (packetNetwork D b s u).Edge //
      (packetNetwork D b s u).src e = v ∨ (packetNetwork D b s u).dst e = v}) →
        Fin ((packetNetwork D b s u).width i.val) → Bool)
    (x : {p : Ends n // (packetNetwork D b s u).attach p = v} → Fin (h*b) → Bool) :
    Row (b := b) (s := s) u v :=
  (⟨fun e hv => (wordBits _).symm (x ⟨(e,false),hv.symm⟩),
    fun e hv => (wordBits _).symm (x ⟨(e,true),hv.symm⟩)⟩,
   ⟨fun e hv => (wordBits _).symm (y ⟨e,Or.inl hv.symm⟩),
    fun e hv => (wordBits _).symm (y ⟨e,Or.inr hv.symm⟩)⟩)

/-- Physical packet lookup identifies the full tagged table address, not just the value
of that row. Distinct positions can hold equal or zero field constants. -/
theorem packetTables_row {A : Type*} (ids : TableEntry n b h K s → A) (D : ℕ)
    (u : Selector n K h) (v : Vertex (n+1)) (y x) :
    packetTables ids D u v y x = ids ⟨u,v,packetRow D b s u v y x⟩ := rfl

/-- The Boolean digits of a selected row can be read directly from the physical ends
and incident edges. This reindexing introduces no fresh per-vertex cable assignments. -/
theorem packetRow_bits (u : Selector n K h) (v : Vertex (n+1)) (y x)
    (k : RowBit u v b s) :
    rowBits u v b s (packetRow D b s u v y x) k =
      match k with
      | .inl (.inl ⟨e,j⟩) => x ⟨(e.val,false),e.property⟩ j
      | .inl (.inr ⟨e,j⟩) => x ⟨(e.val,true),e.property⟩ j
      | .inr (.inl ⟨e,j⟩) => y ⟨e.val,Or.inl e.property⟩ j
      | .inr (.inr ⟨e,j⟩) => y ⟨e.val,Or.inr e.property⟩ j := by
  cases k with
  | inl k | inr k =>
    cases k with
    | inl k | inr k =>
      first
      | exact congrFun ((wordBits _).apply_symm_apply (x ⟨(_,false),k.1.property⟩)) k.2
      | exact congrFun ((wordBits _).apply_symm_apply (x ⟨(_,true),k.1.property⟩)) k.2
      | exact congrFun ((wordBits _).apply_symm_apply (y ⟨k.1.val,Or.inl k.1.property⟩)) k.2
      | exact congrFun ((wordBits _).apply_symm_apply (y ⟨k.1.val,Or.inr k.1.property⟩)) k.2

/-- Fixed number of physical digits for the given selector and vertex. -/
noncomputable def rowWidth (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) : ℕ :=
  Fintype.card (RowBit u v b s)

/-- The finite directory orders local digit positions once for all input lengths. -/
noncomputable def bitOrder (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) :
    RowBit u v b s ≃ Fin (rowWidth u v b s) := Fintype.equivFin _

/-- Row-number correspondence used in the native table. -/
noncomputable def rowIndex (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) :
    Row (b := b) (s := s) u v ≃ Fin (2^(rowWidth u v b s)) :=
  ((rowBits u v b s).trans ((bitOrder u v b s).arrowCongr (Equiv.refl _))).trans
    (wordBits _).symm

/-- List of actual incident bits for the most-significant-first indirect gather. -/
noncomputable def physicalDigits (u : Selector n K h) (v : Vertex (n+1))
    (r : Row (b := b) (s := s) u v) : List Bool :=
  (List.ofFn fun k => rowBits u v b s r ((bitOrder u v b s).symm k)).reverse

/-- Native accumulation of the physical digit list produces the exact finite table row. -/
theorem physicalDigits_index (u : Selector n K h) (v : Vertex (n+1))
    (r : Row (b := b) (s := s) u v) :
    DiagonalTallyGather.readDigits 0 (physicalDigits u v r) = (rowIndex u v b s r).val := by
  rw [physicalDigits,DiagonalTallyGather.readDigits_reverse]
  convert VPVNP.TapeWord.value_wordBits (rowIndex u v b s r) using 2
  unfold rowIndex VPVNP.BurstRAM.wordBits
  simp [Equiv.arrowCongr,Function.comp_def]

end Cube.Tally

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionSenderWords

/-! # Multiplicity and runtime after scheduling the transmission directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The finite words indexed by the actual locally shared slots that pass every
remote source/link comparison. Intermediate memories are obtained by the canonical
decoder; the predicate contains no machine-run or permittedness hypotheses. -/
def SenderWords (rows : ℕ → Range w) (pub : Arg → Word w) (m : Memory w) :=
  let team := directoryFrame pub m 0
  let count := (directoryFrame pub m 13).val
  {b : Fin (choiceOffset rows team count) → Bool // ∀ i < count,
    (rows i).senderMatches team pub (tableMemory rows team pub m (decodeChoices rows team (List.ofFn b)) i)}

/-- The checked scheduler and destination allocations reduce the finite assignment
domain to the explicit physical sender comparisons. Each passing word has exactly
one history, realizes its decoded memory fold with positive signs, and pays only for
incident bits in addition to the public directory scan. -/
theorem scheduled_sender_equiv {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (a : Schedule f width pub m)
    (spans : ∀ i < (directoryFrame pub m 13).val, ScheduledRange f width (rows i))
    (kind : ∀ i < (directoryFrame pub m 13).val, (rows i).kind = 0 ∨ (rows i).kind = 1)
    (sep : ∀ i < (directoryFrame pub m 13).val,
      (rows i).scheduleSeparated (directoryFrame pub m 0) pub m f.teams)
    (sourceFit : ∀ i < (directoryFrame pub m 13).val,
      (rows i).selected (directoryFrame pub m 0) = some (some .sendData) →
        (rows i).source.val+(rows i).width.val ≤ 2^w)
    (table : ∀ bits : ℕ → ℕ → Bool, ∀ i < (directoryFrame pub m 13).val,
      rangeAt (tableMemory rows (directoryFrame pub m 0) pub m bits i)
        (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = rows i) :
    let team := directoryFrame pub m 0
    let count := (directoryFrame pub m 13).val
    ∃ E : SenderWords rows pub m ≃ TableReturn pub macros s m, ∀ b,
      (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val ∧
      (E b).val.2.2 = tableMemory rows team pub m (decodeChoices rows team (List.ofFn b.val)) count ∧
      traceCost (E b).val.1 ≤ 256*(1+count+∑ i ∈ Finset.range count, (rows i).incident team) ∧
      ∀ e ∈ (E b).val.1, e.sign = .plus := by
  let team := directoryFrame pub m 0
  let count := (directoryFrame pub m 13).val
  have ht : team.val = f.team := by simpa [team,directoryFrame,frameField,readings] using a.frame.1
  have hs := allTableArithmetic rows team a ht count spans sep
  have ok (b : SenderWords rows pub m) :
      ∀ i < count, (rows i).allowed team pub (tableMemory rows team pub m
        (decodeChoices rows team (List.ofFn b.val)) i) (decodeChoices rows team (List.ofFn b.val) i) :=
    fun i hi => (table_allowed_iff_senderMatches rows team a ht count spans kind sep sourceFit _ hi).mpr (b.property i hi)
  let H (b : Fin (choiceOffset rows team count) → Bool) := List.ofFn b
  have round (b : Fin (choiceOffset rows team count) → Bool) :
      tableChoiceBits rows team (decodeChoices rows team (H b)) count = H b :=
    tableChoiceBits_decodeChoices rows team (H b) List.length_ofFn
  let equiv : SenderWords rows pub m ≃ PermittedWords rows pub m := Equiv.subtypeEquivRight fun b => by
    constructor
    · intro matchBits
      exact ⟨decodeChoices rows team (H b), ok ⟨b,matchBits⟩, round b⟩
    · rintro ⟨bits,permit,stream⟩ i hi
      apply (table_allowed_iff_senderMatches rows team a ht count spans kind sep sourceFit _ hi).mp
      rw [← stream]
      exact (decodeChoices_allowed rows team pub m bits count i hi).mpr (permit i hi)
  obtain ⟨E, guesses⟩ := table_return_equiv rows pub macros m s table hs
  refine ⟨equiv.trans E, fun b => ?_⟩
  have stream := guesses (equiv b)
  change (E (equiv b)).val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val at stream
  obtain ⟨mem,cost,signs⟩ := table_return_effects rows pub macros m s
    (decodeChoices rows team (H b.val)) (table _) (ok b) (E (equiv b)) (stream.trans (round b.val).symm)
  exact ⟨stream,mem,cost.trans (directory_tick_bound ..),signs⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionSenderStable

/-!
# Sender acceptance is independent of preceding local choices

The sender reads an origin and an exterior input selected by an immutable routing table.
Only destination slots are writable during the sparse directory scan. Protecting those two
input regions fixes the acceptance of a sender row before any locally shared bits are guessed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0175 (selected_remote remote peerWord)

variable {w : ℕ}

/-- For a data sender, the local team is the first endpoint and the second endpoint differs. -/
theorem Range.sender_endpoints {r : Range w} {self : Word w}
    (sel : r.selected self = some (some .sendData)) : self = r.teamA ∧ r.teamA ≠ r.teamB := by
  obtain ⟨hne, ha | hb⟩ := selected_remote sel (by trivial)
  · exact ⟨ha.1,hne⟩
  · exact (hne (show r.teamB = r.teamA from hb.2).symm).elim

/-- An immutable schedule gives the same physical address for an arbitrary fitted relay leg. -/
theorem KeepsSchedule.routedAddress {pub : Arg → ℕ} {R : ℕ} {m m' : ℕ → ℕ}
    (keep : KeepsSchedule pub R m m') (teams : frameField pub m 1 = R)
    (u v y : Fin R) (q : ℕ) :
    routedAddress pub m' u v y q = routedAddress pub m u v y q := by
  have hfront : m' (tripleIndex (frameField pub m 17) R u v y) = m _ :=
    keep _ (.inr (.inl ⟨u,v,y,rfl⟩))
  have htotal : m' (pairIndex (frameField pub m 18) R v u) = m _ :=
    keep _ (.inr (.inr ⟨v,u,rfl⟩))
  simp only [BorderVNP.RoutingISA.routedAddress, legPosition, keep.field (by decide : 0 ≤ 25),
    keep.field (by decide : 1 ≤ 25), keep.field (by decide : 3 ≤ 25), keep.field (by decide : 4 ≤ 25),
    keep.field (by decide : 5 ≤ 25), keep.field (by decide : 17 ≤ 25),
    keep.field (by decide : 18 ≤ 25), teams, hfront, htotal]

/-- Any earlier writes outside the routing schedule leave the actual endpoint selected for
a sender at the same address, including the ordinal division and the cyclic relay choice. -/
theorem Range.senderAddress_of_keeps {r : Range w} {pub : Arg → Word w} {m m' : Memory w}
    {f : BroadcastFrame} (im : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (keep : KeepsSchedule (readings pub) f.teams (readings m) (readings m'))
    (self : Word w) (hs : self.val = f.team) (sel : r.selected self = some (some .sendData))
    (hB : r.teamB.val < f.teams) (j : ℕ) :
    r.senderAddress pub m' j = r.senderAddress pub m j := by
  obtain ⟨rfl, hd⟩ := r.sender_endpoints sel
  let u : Fin f.teams := ⟨f.team,fit.own⟩
  let v : Fin f.teams := ⟨r.teamB.val,hB⟩
  have huv : u ≠ v := fun e => hd (Fin.ext (hs.trans (congrArg Fin.val e)))
  let z := Routing.relay fit.three huv (r.ordinal.val+j)
  have hrelay : endpointRelay f.teams f.team r.teamB.val (r.ordinal.val+j) = z.val :=
    endpointRelay_eq fit.three huv _
  have eq := keep.routedAddress im.2.1 u z v ((r.ordinal.val+j)/(f.teams-2))
  simpa only [Range.senderAddress, keep.field (by decide : 0 ≤ 25),
    keep.field (by decide : 1 ≤ 25), im.1, im.2.1, hrelay] using eq

/-- A protected address lies outside every destination interval actually written for
this descriptor and team. Unused destination fields are immaterial. -/
def Range.protectsCell (r : Range w) (self : Word w) (a : ℕ) : Prop :=
  ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
    (r.bank self d).val+r.width.val ≤ 2^w ∧
      (a < (r.bank self d).val ∨ (r.bank self d).val+r.width.val ≤ a)

private theorem Range.apply_protected {r : Range w} {self : Word w} {a : ℕ}
    (protect : r.protectsCell self a) (pub : Arg → Word w) (m : Memory w) (bits : ℕ → Bool) :
    r.apply self pub m bits a = m a := by
  cases sel : r.selected self with
  | none => simp [Range.apply,sel]
  | some role =>
    cases role with
    | none => simp [Range.apply,sel,finishedMemory]
    | some mode =>
      simp only [Range.apply, sel, Option.elim_some, finishedMemory]
      exact rangeMemory_eq_of_outside mode pub (r.bank self) m bits r.width.val a
        (fun d hd => (protect mode sel d hd).1) (fun d hd => (protect mode sel d hd).2)

/-- A directory prefix preserves a protected source or exterior bit through the true
memory changes of every earlier incident row. -/
theorem tableMemory_protected (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) (bits : ℕ → ℕ → Bool) (k a : ℕ)
    (protect : ∀ i < k, (rows i).protectsCell self a) : tableMemory rows self pub m bits k a = m a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (Range.apply_protected (protect k (by omega)) pub _ _).trans (ih fun i hi => protect i (by omega))

/-- The sender constraints in the prefix memory equal the constraints on the original
literal/substitution and physical wire words when their two read addresses are protected. -/
theorem table_senderMatches_stable {f : BroadcastFrame} (rows : ℕ → Range w) (self : Word w)
    (pub : Arg → Word w) (m : Memory w) (bits : ℕ → ℕ → Bool) (k : ℕ)
    (im : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val) (hs : self.val = f.team)
    (sep : ∀ i < k, (rows i).scheduleSeparated self pub m f.teams)
    (peer : (rows k).teamB.val < f.teams)
    (protect : (rows k).selected self = some (some .sendData) → ∀ j < (rows k).width.val,
      ∀ i < k, (rows i).protectsCell self ((rows k).source.val+j) ∧
        (rows i).protectsCell self ((rows k).senderAddress pub m j)) :
    (rows k).senderMatches self pub (tableMemory rows self pub m bits k) ↔
      (rows k).senderMatches self pub m := by
  have keep := tableMemory_keepsSchedule rows self pub m bits f.teams k sep
  apply forall_congr'
  intro sel
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [Range.senderAddress_of_keeps im fit keep self hs sel peer j,
    tableMemory_protected rows self pub m bits k ((rows k).source.val+j) (fun i hi => (protect sel j hj i hi).1),
    tableMemory_protected rows self pub m bits k ((rows k).senderAddress pub m j) (fun i hi => (protect sel j hj i hi).2)]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeHostScatterCache

/-! # Resolving physical label, ordinal, metadata and endpoint pointers on an owned live row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Native cache fill after the owner check. Registers 15 through 22 are the exact
per-cable ABI for the inner bit copy. -/
def cache (side : Bool) : Code := .block [
  .constant 21 (if side then 1 else 0),
  .binary .add 36 6 31,.load 36 36,.binary .add 37 6 32,.load 37 37,
  .binary .mul 16 36 7,.binary .add 16 16 37,.binary .add 37 8 13,.load 17 37,
  .binary .mul 37 3 16,.binary .add 37 11 37,.load 18 37,.binary .add 37 37 1,.load 19 37,
  .binary .add 37 37 1,.load 20 37,.binary .add 34 34 1,.load 22 34,
  .binary .mul 37 2 13,.binary .add 37 10 37,.binary .add 37 37 21,.load 37 37,.binary .add 22 22 37]

set_option maxHeartbeats 2000000 in
/-- Execute all address calculations and reads of the native scatter ABI on the actual input rows. -/
theorem run_cache {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count) (side : Bool)
    (s : Bank w) (m : Memory w) (h : Owner l before i side (.ofWords s m))
    (frozen : l.Frozen before (readings m)) (owned : l.Owned before i side) :
    BoundedRun pub macros (cache side) s m (cache side).slots (fun z => l.Ready z ∧ z.reg 13 = i ∧
      (l.cached before i side).Ready z ∧ z.mem = readings m) := by
  let z := NatState.ofWords s m
  have r0 : z.reg 0 = 0 := h.ready 0 (by decide)
  have r1 : z.reg 1 = 1 := h.ready 1 (by decide)
  have r2 : z.reg 2 = 2 := h.ready 2 (by decide)
  have r3 : z.reg 3 = 3 := h.ready 3 (by decide)
  have r6 : z.reg 6 = l.labels := h.ready 6 (by decide)
  have r7 : z.reg 7 = l.alphabet := h.ready 7 (by decide)
  have r8 : z.reg 8 = l.ordinals := h.ready 8 (by decide)
  have r10 : z.reg 10 = l.relative := h.ready 10 (by decide)
  have r11 : z.reg 11 = l.pairs := h.ready 11 (by decide)
  have r12 : z.reg 12 = l.singles := h.ready 12 (by decide)
  have r13 : z.reg 13 = i := h.index
  have r15 : z.reg 15 = l.width before i := h.fields.1
  have r24 : z.reg 24 = l.packets := h.ready 24 (by decide)
  have r25 : z.reg 25 = l.blocks := h.ready 25 (by decide)
  have r26 : z.reg 26 = l.bc := h.ready 26 (by decide)
  have r27 : z.reg 27 = l.bankWidth := h.ready 27 (by decide)
  have r28 : z.reg 28 = l.selectorWidth := h.ready 28 (by decide)
  have r31 : z.reg 31 = l.cell before i false := h.fields.2.1
  have r32 : z.reg 32 = l.cell before i true := h.fields.2.2
  have r34 : z.reg 34 = l.cells+2*l.cell before i side := h.pointer
  have rd (a : ℕ) (ha : a ∈ l.rowReads before i side) : z.mem a = before a := frozen.read hi side a ha
  have ha := fit.rowFit i hi side owned
  let a := l.pairs + 3*l.key before i
  let s0 := l.labels+l.cell before i false
  let s1 := l.labels+l.cell before i true
  let e0 := l.cells+2*l.cell before i side+1
  let e1 := l.relative+2*i+side.toNat
  have rs0 := rd s0 (by simp [Layout.rowReads,s0])
  have rs1 := rd s1 (by simp [Layout.rowReads,s1])
  have rord := rd (l.ordinals+i) (by simp [Layout.rowReads])
  have ra := rd a (by simp [Layout.rowReads,a])
  have rb := rd (a+1) (by simp [Layout.rowReads,a])
  have rc := rd (a+1+1) (by simp [Layout.rowReads,a,Nat.add_assoc])
  have re0 := rd e0 (by simp [Layout.rowReads,e0])
  have re1 := rd e1 (by simp [Layout.rowReads,e1])
  have ka : before s0*l.alphabet+before s1 = l.key before i := rfl
  have a0 := ha s0 (by simp [Layout.rowReads,s0])
  have a1 := ha s1 (by simp [Layout.rowReads,s1])
  have ao := ha (l.ordinals+i) (by simp [Layout.rowReads])
  have ab := ha (a+2) (by simp [Layout.rowReads,a])
  have ae0 := ha e0 (by simp [Layout.rowReads,e0])
  have ae1 := ha e1 (by simp [Layout.rowReads,e1])
  have adest : before e0 + before e1 < 2^w := by
    have hh := fit.destFit i hi side owned
    change before e0 + before e1 + _ ≤ 2^w at hh
    have hpos := owned.1
    omega
  have sf : (if side then (1 : Word 8) else 0).val = side.toNat := by cases side <;> rfl
  have spos : side.toNat < 2^w := (Bool.toNat_le side).trans_lt (by have := (s 3).isLt; change (s 3).val = 3 at r3; omega)
  dsimp only [s0,s1,a,e0,e1] at rs0 rs1 re0 re1 ka ra rb rc adest
  have safe : (cache side).fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [cache,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,r1,r2,r3,r6,r7,r8,r10,r11,r13,r31,r32,r34,sf,spos,
      rs0,rs1,ka,re0,re1,adest]
    dsimp only [s0,s1,a,e0,e1] at *
    omega
  have run := keep_directory ((cache side).runFixed pub macros s m safe) (by cases side <;> decide) h.ready h.index
  apply run.mono le_rfl
  rintro _ ⟨hr,hi',rfl⟩
  refine ⟨hr,hi',?_,?_⟩
  · change BitFields.Ready (l.cached before i side) ((cache side).fixedEval (readings pub) z)
    simp (config := {decide := true}) [cache,Code.block,Code.fixedEval,Code.evalNat,addressOp,BitFields.Ready,
      BitFields.read,Layout.cached,Layout.dest,r0,r1,r2,r3,r6,r7,r8,r10,r11,r12,r13,r15,r24,r25,r26,r27,r28,
      r31,r32,r34,sf,rs0,rs1,ka,rord,ra,rb,rc,re0,re1]
  · simp [cache,Code.block,Code.fixedEval,NatState.ofWords]

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeGroupWeightProgram

/-! # Native sparse assembly of the actual team-weight vector -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- All three histogram passes start from the ordinary allocated input frame. -/
def program : Code := .block [setup,Phase.init.scan,Phase.shared.scan,Phase.data.scan]

/-- Each group, ordered declaration pair and packed cell is visited once. -/
def ticks (l : Layout) := setup.slots + (Phase.init.ticks l + (Phase.shared.ticks l + Phase.data.ticks l))

/-- Complete output in the physical frame-75 interval. -/
structure Result (l : Layout) (orig mem : ℕ → ℕ) : Prop where
  /-- Each public group has its exact rational charge in millionths of a word. -/
  weights : ∀ s < l.groups, mem (l.weights+s) = l.weight orig s
  /-- Every other physical word survives the histogram program. -/
  outside : ∀ a, (∀ s < l.groups, a ≠ l.weights+s) → mem a = orig a

/-- From actual declared lengths, cell labels and receiving data words, the finite
program computes each weight exactly, preserving every other memory address. -/
theorem run_program {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (hf : readings pub 0 = l.frame)
    (fields : l.Fields (readings m)) (room : l.SetupRoom w) (fit : l.Fits w (readings m)) :
    BoundedRun pub macros program s m (ticks l) (fun z => Result l (readings m) z.mem) := by
  apply (run_setup pub macros l s m fields room hf).seq
  rintro u mu ⟨hr,hm⟩
  change readings mu = readings m at hm
  have initial : Image .init l (readings m) (readings mu) 0 := by
    rw [hm]
    exact ⟨fun _ _ => by simp [Phase.value], fun _ _ => rfl⟩
  apply (Phase.init.run_scan pub macros l _ u mu fit hr initial).seq
  rintro v mv ⟨hr',ht⟩
  have shared : Image .shared l (readings m) (readings mv) 0 := by
    refine ⟨fun k hk => ?_, ht.outside⟩
    have hv := ht.weights k hk
    simpa [Phase.value,Phase.count,hk,NatState.ofWords,Layout.sharedTotal,TeamNative.scaledWeight] using hv
  apply (Phase.shared.run_scan pub macros l _ v mv fit hr' shared).seq
  rintro u' mu' ⟨hr'',hs⟩
  have data : Image .data l (readings m) (readings mu') 0 := by
    refine ⟨fun k hk => ?_, hs.outside⟩
    simpa [Phase.value,Phase.count,NatState.ofWords,Layout.dataTotal] using hs.weights k hk
  apply (Phase.data.run_scan pub macros l _ u' mu' fit hr'' data).mono le_rfl
  exact fun _ h => ⟨h.2.weights,h.2.outside⟩

/-- Deterministic public bytecode suffices for all three passes. -/
theorem program_deterministic : program.deterministic = true := by decide

/-- A constant setup, a linear scan of cells and a quadratic scan of the symbol
alphabet give the tick bound. -/
theorem ticks_le (l : Layout) :
    ticks l ≤ setup.slots + 32*(l.groups*l.groups+l.cells+l.groups)+6 := by
  change setup.slots + (l.groups*(Phase.init.body.slots+1)+2 +
    (l.groups*l.groups*(Phase.shared.body.slots+1)+2 + (l.cells*(Phase.data.body.slots+1)+2))) ≤ _
  have h0 : Phase.init.body.slots+1 ≤ 32 := by decide
  have h1 : Phase.shared.body.slots+1 ≤ 32 := by decide
  have h2 : Phase.data.body.slots+1 ≤ 32 := by decide
  have b0 := Nat.mul_le_mul_left l.groups h0
  have b1 := Nat.mul_le_mul_left (l.groups*l.groups) h1
  have b2 := Nat.mul_le_mul_left l.cells h2
  rw [show 32*(l.groups*l.groups+l.cells+l.groups) = (l.groups*l.groups)*32+l.cells*32+l.groups*32 by ring]
  omega

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentBucketProgram

/-! # The actual linear-time stable bucket program on the sparse input fragment stream -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0158 (outside_of_apart)

/-- The same fixed evaluator code reads the real controller, constructs its cell
headers and writes every occupied input interval exactly once. -/
def program : Code := setup.seq (prefixProgram.seq scatter)

/-- Native postcondition of the three passes on the initialized physical memory. -/
structure Result (l : Layout) (tag : Fin l.rows → Fin l.cells) (p : Fin l.rows → Fin 3 → ℕ)
    (before z : NatState) : Prop where
  ready : l.Ready z
  root : z.reg 0 = before.reg 0
  starts : ∀ c : Fin l.cells, z.mem (l.pairs+2*c.val) = start tag c.val
  counts : ∀ c : Fin l.cells, z.mem (l.pairs+2*c.val+1) = count tag c
  cursors : ∀ c : Fin l.cells, z.mem (l.cursors+c.val) = start tag c.val + count tag c
  fields : ∀ i : Fin l.rows, ∀ j : Fin 3, z.mem (l.triples+3*(dest tag i).val+j.val) = p i j
  other : ∀ a, Outside l.pairs (2*l.cells) a → Outside l.triples (3*l.rows) a →
    Outside l.cursors l.cells a → z.mem a = before.mem a

/-- Reading a cell's contiguous output slice yields exactly its original
subsequence of triples, in the order supplied by the native fragment emitter. -/
theorem Result.stable {l : Layout} {tag : Fin l.rows → Fin l.cells} {p : Fin l.rows → Fin 3 → ℕ} {before z}
    (h : Result l tag p before z) (c : Fin l.cells) :
    (List.finRange (count tag c)).map (fun k => fun j : Fin 3 =>
      z.mem (l.triples+3*(start tag c.val+k.val)+j.val)) =
        ((List.finRange l.rows).filter (fun i => tag i = c)).map p := by
  rw [← stable_cell tag p c]
  apply List.map_congr_left
  intro k _
  funext j
  have hr := h.fields ((dest tag).symm (cellPos tag c k)) j
  rwa [Equiv.apply_symm_apply,cellPos_val] at hr

private theorem prefixInput {l : Layout} {tag : Fin l.rows → Fin l.cells} {p : Fin l.rows → Fin 3 → ℕ}
    {w : ℕ} {z before : NatState} (fit : l.Fits w) (h : l.PrefixReady tag before z)
    (input : l.Input tag p before.mem) : l.Input tag p z.mem := by
  have read (i : Fin l.rows) (j : ℕ) (hj : j < 4) :
      z.mem (l.quads+4*i.val+j) = before.mem (l.quads+4*i.val+j) := by
    have bound : 4*i.val+j < 4*l.rows := by have := i.isLt; omega
    rw [Nat.add_assoc]
    exact h.frame _ (outside_of_apart fit.qp bound) (outside_of_apart fit.qc bound)
  refine ⟨fun i => (read i 0 (by decide)).trans (input.cell i),fun i j => ?_⟩
  rw [Nat.add_assoc,read i (1+j.val) (by have := j.isLt; omega),← Nat.add_assoc]
  exact input.field i j

/-- The fully linked code has a constant cost per occupied fragment and per cell,
with no cost proportional to the logical input width or sparse address gaps. -/
theorem program_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (tag : Fin l.rows → Fin l.cells) (p : Fin l.rows → Fin 3 → ℕ) (frame ctl : ℕ)
    (fit : l.Fits w) (input : l.Input tag p (readings m)) (addr : readings pub 0 = frame)
    (hdr : l.Header frame ctl (readings m)) (fr : frame+92 < 2^w) (cr : ctl+33 < 2^w) :
    BoundedRun pub macros program s m (31+19*l.cells+38*l.rows) (Result l tag p (.ofWords s m)) := by
  have load := setup_run pub macros s m l frame ctl addr hdr fr cr
  have all := load.seq (Q:=Result l tag p (.ofWords s m)) (t:=(7+19*l.cells+13*l.rows)+(2+l.rows*(scatterStep.slots+1)))
    (fun b mb header => by
      obtain ⟨rd,root,mem⟩ := header
      change readings mb = readings m at mem
      have inp : l.Input tag p (readings mb) := mem ▸ input
      apply (prefixProgram_run l fit tag p pub macros b mb rd inp).seq
      intro c mc pf
      have pass := scatter_run tag p pub macros fit c mc pf.ready (prefixInput fit pf inp) pf.cursors
      apply pass.mono le_rfl
      rintro z ⟨endReady,endRoot,h⟩
      have keep (k : Fin l.cells) (offset : ℕ) (ho : offset < 2) :
          z.mem (l.pairs+2*k.val+offset) = readings mc (l.pairs+2*k.val+offset) := by
        have bound : 2*k.val+offset < 2*l.cells := by have := k.isLt; omega
        rw [Nat.add_assoc]
        exact h.other _ (outside_of_apart fit.pt bound) (outside_of_apart fit.pc bound)
      refine ⟨endReady,endRoot.trans (pf.root.trans root),?_,?_,?_,fun i => h.written i i.isLt,?_⟩
      · intro k
        have base := pf.starts k
        change readings mc (l.startAddr k.val) = _ at base
        rw [Layout.startAddr,← two_mul] at base
        exact (keep k 0 (by decide)).trans base
      · intro k
        have b := pf.counts k
        change readings mc (l.countAddr k.val) = _ at b
        rw [Layout.countAddr,← two_mul] at b
        exact (keep k 1 (by decide)).trans b
      · intro k
        rw [h.cursor,prior_end]
      · intro a pa ta ca
        exact (h.other a ta ca).trans ((pf.frame a pa ca).trans (congrFun mem a)))
  apply all.mono _ (fun _ h => h)
  change 22+((7+19*l.cells+13*l.rows)+(2+l.rows*(24+1))) ≤ _
  omega

/-- All passes are ordinary deterministic native instructions and reach the
enclosing evaluator's continuation. -/
theorem program_control : program.deterministic = true ∧ program.withoutAccept = true := by decide

/-- Every chronological step is positive and consumes no private choice bit. -/
theorem program_unsigned : program.unsigned = true := by decide

end FragmentBucket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingWireNative

/-! # Native success and soundness at the logical message coordinates

The compiled header, relay and padding instruction fragments return on exactly
their local clauses of the exterior assignment. Their original time bounds
and final memory properties are retained.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
  {u : Fin (R+1)} (A : TransferBank G pin ext L.width w L.header u)

/-- Native header-copy and comparison on an actual processor input, at its proved
clock, return exactly when the incident messages have one common broadcast. -/
theorem TransferBank.native_broadcast (hw : 0 < w) (macros : TeamOpcode.Macros w 8) (s : Bank w) :
    let f := G.transferFrame u L.header A.dst
    TestRun A.pub macros readBroadcast s A.mem f.readTicks
      (∀ b c : Block (R+1), Incident u b → Incident u c →
        (L.exteriorEquiv ext).broadcast b = (L.exteriorEquiv ext).broadcast c)
      (fun z => f.Stable z.reg ∧ z.mem = f.copied (readings A.mem) f.header) := by
  intro f
  have hp := f.partner_spec L.three
  let v : Fin (R+1) := ⟨f.partner,hp.2⟩
  have hd : u ≠ v := fun he => hp.1 (congrArg Fin.val he.symm)
  have bits : f.ReferenceBits (readings A.mem) := by
    intro j hj
    exact (G.read_message_header L u v hd pin ext A.ibase A.hbase A.starbase A.mem A.physical
      hw ⟨j,hj⟩).trans_lt (Bool.toNat_lt _)
  exact (readBroadcast_test f A.pub macros s A.mem A.schedule.frame A.schedule.fit bits).mono
    le_rfl (A.broadcast_iff hw) (fun _ h => h)

/-- Native scan over all incident padding positions. Every return validates the typed
padding bits, and zero padding supplies a returning run within the same cost. -/
theorem TransferBank.native_padding (hw : 0 < w) (macros : TeamOpcode.Macros w 8) (s : Bank w) :
    let f := G.transferFrame u L.header A.dst
    NativeLinkCheck A.pub macros checkPadding s A.mem
      (f.linkCheckTicks (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots)
      (∀ (v : Fin (R+1)) (hd : u ≠ v) (i : Fin (L.slack (blockOf u v hd))),
        (L.exteriorEquiv ext).padding ⟨blockOf u v hd,i⟩ = false) := by
  intro f
  have h := checkPadding_schedule f A.pub macros s A.mem A.schedule.frame A.schedule.fit L.width
    A.schedule.table A.schedule.pair A.schedule.capacity
  constructor
  · intro good
    exact h.complete (fun v hv => ((A.padding_iff hw v (fun h => hv (congrArg Fin.val h.symm)))).mpr (good v _))
  · intro es q m run
    obtain ⟨hm,pass⟩ := h.sound run
    exact ⟨hm, fun v hd => (A.padding_iff hw v hd).mp (pass v (fun eq => hd (Fin.ext eq.symm)))⟩

/-- On an initialized public scheduling table the actual relay code tests the two
copies of every oriented message bit. The frame bounds apply at the real RAM word width. -/
theorem TransferBank.native_relays (hw : 0 < w) (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (l : TableLayout) (row : ℕ → TableRow) (hcount : l.teams = R+1)
    (hwidth : L.width = fun a b => l.widthMatrix row (Fin.cast hcount.symm a) (Fin.cast hcount.symm b))
    (al : l.Allocated w) (fit : l.RowsFit w row) (base : (A.pub 0).val = l.frame)
    (fields : l.frameFields (readings A.mem))
    (widths : ∀ i < l.teams^2, readings A.mem (l.widths+i) = l.pairWidth row l.count i)
    (space : RelayRooms w l.teams (fun x y => l.partnerLength row x u.val y)
      (readings A.pub) (readings A.mem) u.val) :
    let len := fun x y => l.partnerLength row x u.val y
    TestRun A.pub macros checkRelays s A.mem (relayCheckCost l.teams len)
      (∀ (x : Fin (R+1)) (p : Hop L.three L.width x u),
        (L.exteriorEquiv ext).hop x u p = (L.exteriorEquiv ext).hop p.1 u (otherHop L.three L.width p))
      (RelayState l (readings A.mem) u.val l.teams) := by
  intro len
  obtain ⟨frame,teams,count,records,widthsBase,offsets,used,ordinals⟩ := l
  change teams = R+1 at hcount
  subst teams
  let l : TableLayout := ⟨frame,R+1,count,records,widthsBase,offsets,used,ordinals⟩
  have hmat : L.width = l.widthMatrix row := hwidth
  have chk := checkRelays_test A.pub macros al row s A.mem fit base fields A.schedule.frame.1 u.isLt widths space
  apply chk.mono le_rfl _ (fun _ h => h)
  refine (relayChecks_iff_hops l row L.three u (readings A.pub) (readings A.mem)).trans ?_
  rw [← hmat]
  exact forall_congr' fun x => forall_congr' fun p => A.relay_hop_iff hw p

end TeamContraction

end BorderVNP
end Computability
end OAI

end
