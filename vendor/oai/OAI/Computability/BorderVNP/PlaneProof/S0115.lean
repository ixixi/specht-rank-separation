module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0083
public import OAI.Computability.BorderVNP.PlaneProof.S0100
public import OAI.Computability.BorderVNP.PlaneProof.S0104
public import OAI.Computability.BorderVNP.PlaneProof.S0102
public import OAI.Computability.BorderVNP.PlaneProof.S0056
public import OAI.Computability.BorderVNP.PlaneProof.S0106
public import OAI.Computability.BorderVNP.PlaneProof.S0082
public import OAI.Computability.BorderVNP.PlaneProof.S0017
public import OAI.Computability.BorderVNP.PlaneProof.S0096
public import OAI.Computability.BorderVNP.PlaneProof.S0103
public import OAI.Computability.BorderVNP.PlaneProof.S0105
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeISARowAccum

/-! # Counting the selected directions of one physical cube packet

The selector supplies one directed edge per slot. A word encodes its vertex
followed by its direction in mixed radix, so its remainder modulo the cube
dimension is the candidate cut. Each slot causes one increment by the edge
width in the contiguous row array, irrespective of the size of the tensor table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RowAccum

open RoutingISA VPVNP.BurstRAM VPVNP.MotifBase Physical
open scoped BigOperators

/-- The physical edge-width sum in a direction is the sum of selector slots in that direction. -/
theorem packet_direction_sum {n d blocks h K : ℕ} (b s : ℕ)
    (select : Packet n d blocks → Selector n K h) (p : Packet n d blocks) (j : Fin (n+1)) :
    crossCount b s select (.inl p) j = ∑ k : Fin h, if ((select p).2 k).2 = j then s else 0 := by
  classical
  simp only [crossCount,payload]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨v,c⟩ := (select p).2 k
  by_cases eq : c = j
  · subst c
    simp [onEdge]
  · simp [onEdge, Ne.symm eq,eq]

/-- RAM image after the first `i` selected directions have been tallied. -/
def packetImage (original : ℕ → ℕ) (base width : ℕ) (dir : ℕ → ℕ) (i a : ℕ) : ℕ :=
  original a + ∑ k ∈ Finset.range i, if a = base + dir k then width else 0

private theorem packetImage_succ (old : ℕ → ℕ) (base width : ℕ) (dir : ℕ → ℕ) (i : ℕ) :
    Function.update (packetImage old base width dir i) (base+dir i)
      (packetImage old base width dir i (base+dir i) + width) =
      packetImage old base width dir (i+1) := by
  funext a
  by_cases eq : a = base+dir i <;>
    simp [packetImage,eq,Finset.sum_range_succ,Nat.add_assoc]

/-- The final RAM image adds exactly the physical packet's contribution in each candidate cut. -/
theorem packetImage_crossCount {n d blocks K h : ℕ} (b s base : ℕ)
    (select : Packet n d blocks → Selector n K h) (p : Packet n d blocks) (old dir : ℕ → ℕ)
    (digits : ∀ k : Fin h, dir k = ((select p).2 k).2.val) (j : Fin (n+1)) :
    packetImage old base s dir h (base+j) = old (base+j) + crossCount b s select (.inl p) j := by
  rw [packet_direction_sum, packetImage, ← Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [digits, Nat.add_left_cancel_iff, Fin.val_inj]
  split <;> split <;> simp_all

/-- A fixed packet step. Registers 45–49 contain row base, dimension, selector base,
slot count and width. The cursor is 50, and 55 holds one. -/
def packetStep : RoutingISA.Code := .block [
  .binary .add 51 47 50, .load 52 51, .binary .mod 52 52 46,
  .binary .add 53 45 52, .load 54 53, .binary .add 54 54 49, .store 53 54,
  .binary .add 50 50 55]

/-- Initialize the two private loop registers and tally every selected slot. -/
def packetLoop : RoutingISA.Code := .seq (.block [.constant 50 0,.constant 55 1])
  (.whileLt 50 48 packetStep)

private def packetReady (base dim src count width : ℕ) (z : NatState) : Prop :=
  z.reg 45 = base ∧ z.reg 46 = dim ∧ z.reg 47 = src ∧ z.reg 48 = count ∧ z.reg 49 = width

private theorem packetReady_keep {base dim src count width : ℕ} {z : NatState} {c : RoutingISA.Code}
    (hz : packetReady base dim src count width z) (hc : c.protects 50 = true) (env : Arg → ℕ) :
    packetReady base dim src count width (c.fixedEval env z) := by
  obtain ⟨a,b,d,e,f⟩ := hz
  exact ⟨(c.fixedEval_protected env z hc 45 (by decide)).trans a,
    (c.fixedEval_protected env z hc 46 (by decide)).trans b,
    (c.fixedEval_protected env z hc 47 (by decide)).trans d,
    (c.fixedEval_protected env z hc 48 (by decide)).trans e,
    (c.fixedEval_protected env z hc 49 (by decide)).trans f⟩

/-- The actual packet fragment reads every compact edge ordinal and writes its width to
the corresponding candidate total. It leaves every other address intact. -/
theorem packetLoop_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (base dim src count width : ℕ)
    (rb : (r 45).val = base) (rd : (r 46).val = dim) (rs : (r 47).val = src)
    (rc : (r 48).val = count) (rwth : (r 49).val = width)
    (hd : 0 < dim) (room : base+dim ≤ 2^w) (inputs : src+count ≤ 2^w)
    (disjoint : src+count ≤ base ∨ base+dim ≤ src)
    (fit : ∀ j < dim, readings m (base+j) + count*width < 2^w) :
    BoundedRun pub macros packetLoop r m (9*count+3) (fun z =>
      z.mem = packetImage (readings m) base width (fun k => (m (src+k)).val % dim) count) := by
  let old := readings m
  let dir k := (m (src+k)).val % dim
  let image := packetImage old base width dir
  let P i z := packetReady base dim src count width z ∧ z.reg 50 = i ∧ z.reg 55 = 1 ∧ z.mem = image i
  have dlt (i) : dir i < dim := Nat.mod_lt _ hd
  have oneFit : 1 < 2^w := (Nat.succ_le_of_lt hd).trans_lt (rd ▸ (r 46).isLt)
  have regs i z (hz : P i z) : z.reg 50 = i ∧ z.reg 48 = count := ⟨hz.2.1,hz.1.2.2.2.1⟩
  have step (i : ℕ) (hi : i < count) (t : Bank w) (mt : Memory w) (hp : P i (.ofWords t mt)) :
      BoundedRun pub macros packetStep t mt 8 (P (i+1)) := by
    let z := NatState.ofWords t mt
    have hz : packetReady base dim src count width z := hp.1
    obtain ⟨b,d,s,_,v⟩ := hz
    have idx : z.reg 50 = i := hp.2.1
    have one : z.reg 55 = 1 := hp.2.2.1
    have mem : z.mem = image i := hp.2.2.2
    have no (k : ℕ) : src+i ≠ base+dir k := by have := dlt k; omega
    have input : z.mem (src+i) = (m (src+i)).val := by simp [mem,image,packetImage,no,old,readings]
    have da : z.mem (src+i) % dim = dir i := congrArg (· % dim) input
    have acc : z.mem (base+dir i) + width < 2^w := by
      have le : ∑ k ∈ Finset.range i, (if base+dir i = base+dir k then width else 0) ≤ i*width := by
        simpa using Finset.sum_le_sum (s := Finset.range i)
          (g := fun _ => width) (f := fun k => if base+dir i = base+dir k then width else 0)
          (fun _ _ => by split <;> omega)
      have mul := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at mul
      have cap := fit _ (dlt i)
      change readings m _ + _ < _ at cap
      rw [mem]
      change readings m _ + _ + width < _
      omega
    have aFit : src+i < 2^w := by omega
    have bFit : base+dir i < 2^w := by have := dlt i; omega
    have iFit : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt (rc ▸ (r 48).isLt)
    have safe : packetStep.fixedSafe w (readings pub) z := by
      simp (config := {decide := true}) [packetStep, RoutingISA.Code.block,RoutingISA.Code.fixedSafe,
        RoutingISA.Code.fixedEval,RoutingISA.Code.safeReadOnly,RoutingISA.Code.evalNat,
        addressOpFits,addressOp,b,d,s,v,idx,one,da,hd,aFit,bFit,acc,iFit]
    apply (packetStep.runFixed pub macros t mt safe).mono (by decide)
    rintro y rfl
    change P (i+1) (packetStep.fixedEval (readings pub) z)
    refine ⟨packetReady_keep hp.1 (by decide) _,?_,?_,?_⟩
    · simp (config := {decide := true}) [packetStep, RoutingISA.Code.block, RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,addressOp,idx,one]
    · simp (config := {decide := true}) [packetStep, RoutingISA.Code.block, RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,one]
    · simp (config := {decide := true}) [packetStep, RoutingISA.Code.block, RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,addressOp,b,d,s,v,idx,da]
      rw [mem]
      exact packetImage_succ ..
  let init := RoutingISA.Code.block [.constant 50 0,.constant 55 1]
  have ready : packetReady base dim src count width (.ofWords r m) := ⟨rb,rd,rs,rc,rwth⟩
  have run := (init.runFixed pub macros r m (by
    simp [init, RoutingISA.Code.block, RoutingISA.Code.fixedSafe, RoutingISA.Code.safeReadOnly,oneFit])).seq
    (b := .whileLt 50 48 packetStep) (t := (count-0)*(8+1)+1) (Q := P count)
    (fun t mt eq => run_counted_loop pub macros 50 48 packetStep count 8 P regs step 0 (by omega) t mt (by
      rw [eq]
      refine ⟨packetReady_keep ready (by decide) _,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [init,RoutingISA.Code.block,RoutingISA.Code.fixedEval,
          RoutingISA.Code.evalNat,image,old,NatState.ofWords]
      funext a
      simp [packetImage]))
  exact run.mono (by change 2+(count-0)*(8+1)+1 ≤ _; omega) fun _ hz => hz.2.2.2

end Cube.RowAccum

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDirectoryEval

/-! # Register semantics of the placement directory's candidate calculation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA

/-- Immutable loop registers loaded from the common public frame. -/
structure Prepared (d : Layout) (privateBase liveBase : ℕ) (s : Reg → ℕ) : Prop where
  /-- The zero, one and two registers. -/
  constants : s 0 = 0 ∧ s 1 = 1 ∧ s 2 = 2
  /-- Scalar fields in registers 3–10. -/
  sizes : s 3 = d.teams ∧ s 4 = d.processors ∧ s 5 = d.literal ∧ s 6 = d.link ∧
    s 7 = d.sites ∧ s 8 = d.block ∧ s 9 = d.description ∧ s 10 = d.fields
  /-- Public array bases. -/
  bases : s 11 = privateBase ∧ s 12 = liveBase
  /-- Cached candidate counts and input strides. -/
  derived : s 13 = 2*d.entries ∧ s 14 = d.literal/d.block+2 ∧ s 15 = d.literal/2 ∧
    s 16 = d.stride ∧ s 17 = d.literal+(d.teams-1)*d.link ∧ s 18 = d.candidates

/-- Decode the public scalar parameters installed by the layout stage. -/
def frameLayout (pub : Arg → ℕ) (mem : ℕ → ℕ) : Layout :=
  let f := frameField pub mem
  ⟨f 1, f 2, f 3, f 4, f 67, f 68, f 69, f 66, f 70 + 1⟩

/-- The read-only setup computes all the loop sizes and points the writer at the
public output bank. Its starting candidate is zero. -/
theorem setup_eval (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    let t := setup.evalNat pub mem s
    Prepared (frameLayout pub mem) (frameField pub mem 64) (frameField pub mem 65) t ∧
      t 19 = 0 ∧ t 20 = frameField pub mem 8 ∧ t 21 = frameField pub mem 8 := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
    simp (config := { decide := true }) [setup, Code.block, Code.evalNat, readFrameFixed, addressOp,
      frameLayout, Layout.stride, Layout.candidates, Nat.mul_comm]

/-- Read the pair of words at the indexed placement entry. -/
def placement (mem : ℕ → ℕ) (base j : ℕ) : ℕ × ℕ :=
  (mem (base + j*2), mem (base + j*2 + 1))

/-- The seven native result registers in their wire order. -/
def result (s : Reg → ℕ) : Row := ⟨s 32,s 33,s 34,s 35,s 36,s 37,s 38⟩

/-- The overlap fragment returns the actual start, end and saturated width. -/
theorem intersect_eval (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    let i := s 22/s 24+s 25
    let left := i*s 24
    let lo := max (s 22) left
    let hi := min (s 22+s 23) (left+s 24)
    intersection.evalNat pub mem s =
      Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update s 26 i) 27 left) 28 lo) 30 (left+s 24)) 29 hi) 38
          (if hi < lo then s 0 else hi-lo) := by
  dsimp only
  by_cases left : s 22 < (s 22/s 24+s 25)*s 24 <;>
    by_cases right : (s 22/s 24+s 25)*s 24+s 24 < s 22+s 23 <;>
    simp (config := { decide := true }) [intersection, Code.block, Code.evalNat, addressOp,
      left, right, max_def_lt, min_def_lt', Function.update_comm (show (29 : Reg) ≠ 30 by decide),
      Function.update_idem] <;> split <;> simp_all

/-- Every seven-word candidate calculated by the public machine agrees with the
corresponding private-tail or live-site intersection, including zero-width candidates. -/
theorem candidate_eval {d : Layout} {p l : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (h : Prepared d p l s) :
    result (candidate.evalNat pub mem s) = d.row (placement mem p) (placement mem l) (s 19) := by
  rcases h with ⟨⟨h0,h1,h2⟩,⟨h3,h4,h5,h6,h7,h8,h9,h10⟩,⟨h11,h12⟩,⟨h13,h14,h15,h16,h17,h18⟩⟩
  by_cases priv : s 19 < 2*d.entries <;>
    simp (config := { decide := true }) [candidate, Code.block, Code.evalNat, privateCandidate,
      liveCandidate, intersect_eval, getPlacement, addressOp, result, Layout.row, Layout.privateRow,
      Layout.liveRow, placement, slice, priv, h0,h1,h2,h4,h5,h7,h8,h9,h10,h11,h12,h13,
      h14,h15,h16,h17] <;> omega

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedReplay

/-! # Exact RAM path spellings for the fixed timed private table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Macro

open VPVNP.BurstRAM TeamPrivateTape TeamPrivateCall TeamPrivateFragment TeamPrivateTimeout
variable {Q Γ : Type} {m g w : ℕ} (M : TeamSite.Macro Q Γ m g) (mark : Γ)

/-- Exact bounded physical paths witnessing all three return weights on an arbitrary burst. -/
theorem timedEval_iff (N : ℕ) (vs : List (Word w)) (bits : List Bool) (s : TeamRAM.Sign) :
    M.timedEval mark N vs bits = some s ↔ ∃ n ≤ N, ∃ out u,
      Run (M.timedTable mark) n M.start (M.timedInitial mark N vs) bits out u ∧ sign out = s := by
  constructor
  · intro h
    obtain ⟨⟨out,u⟩, hval, hout⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n, hn, hr⟩ := evaluate_spec hval
    exact ⟨n,by omega,out,u,hr,hout⟩
  · rintro ⟨n,hn,out,u,hr,rfl⟩
    simp [timedEval,evaluate_of_run hr (Nat.lt_succ_of_le hn)]

private theorem sign_some_iff (z : Option (Option Bool)) (b : Bool) :
    z.map sign = some (sign (some b)) ↔ z.join = some b := by
  rcases z with _ | (_ | (_ | _)) <;> cases b <;> decide

/-- For each nonzero sign and every burst and choice string, the fixed timed program
recognizes exactly the original native paths with that sign. -/
theorem timedEval_signed (hmark : M.alphabet.blank ≠ mark) (N : ℕ) (vs : List (Word w))
    (bits : List Bool) (s : TeamRAM.Sign) (hs : s ≠ .zero) :
    M.timedEval mark N vs bits = some s ↔ M.eval (N+1) vs bits = some s := by
  let ts := input M.alphabet.blank M.digit M.inputTape (inputBits vs)
  let timed := symbolEval (TeamPrivateTimeout.table M.alphabet.blank mark M.table)
    M.alphabet.blank (N+1) M.start (M.timedSymbols mark N vs) bits
  let raw := symbolEval M.table M.alphabet.blank (N+1) M.start ts bits
  have ht : M.timedEval mark N vs bits = timed.map sign := by
    simpa only [timedEval,timedTable,timedInitial,timed,Option.map_map,Function.comp_def] using
      congrArg (Option.map sign) (symbolEval_tracks M.alphabet _ (N+1) M.start (M.timedSymbols mark N vs) bits)
  have hr : M.eval (N+1) vs bits = raw.map sign := by
    simpa only [Macro.eval,Macro.initial,raw,ts,Option.map_map,Function.comp_def] using
      congrArg (Option.map sign) (symbolEval_tracks M.alphabet M.table (N+1) M.start ts bits)
  have he : timed.join = raw.join := symbolEval_signed M.alphabet.blank mark M.table hmark N M.start [] ts bits
  obtain ⟨b, rfl⟩ : ∃ b, s = sign (some b) := by
    cases s with
    | plus => exact ⟨false,rfl⟩
    | minus => exact ⟨true,rfl⟩
    | zero => contradiction
  rw [ht,hr,sign_some_iff,sign_some_iff,he]

end TeamSite.Macro

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNumberedTallies

/-! # Number the actual subtotal words in the same order as the arithmetic branch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial ParseTable
open scoped BigOperators Classical

variable {Team Team' Param Param' Gadget E : Type*} [Fintype Team] [Fintype Team']
    [Fintype Param] [Fintype Param'] [Fintype Gadget] [Field E] {b : ℕ}

namespace Tally

/-- Relabel both arrays without changing any occurrence. The team map is the
physical row-major enumeration and the parameter map is the chosen numbering
of the actual grammar labels. -/
def renumber (teams : Team ≃ Team') (params : Param ≃ Param')
    (t : Tally Team Param Gadget b) : Tally Team' Param' Gadget b where
  powers i p j := t.powers (teams.symm i) (params.symm p) j
  counts i g := t.counts (teams.symm i) g

omit [Fintype Gadget] in
/-- Numbering sends the formal exponent through the ordinary domain map. -/
theorem renumber_exponents (teams : Team ≃ Team') (params : Param ≃ Param')
    (t : Tally Team Param Gadget b) :
    (t.renumber teams params).exponents = t.exponents.mapDomain params := by
  simp only [exponents, Finsupp.mapDomain_finsetSum, batchExponent, Finsupp.mapDomain_single]
  apply Fintype.sum_equiv teams.symm
  intro i
  apply Fintype.sum_equiv params.symm
  intro p
  simp only [renumber, Equiv.apply_symm_apply]
  rfl

omit [Fintype Param] [Fintype Param'] in
/-- Scalar multiplicities use the identical table-position alphabet. -/
theorem renumber_coefficient (teams : Team ≃ Team') (params : Param ≃ Param')
    (t : Tally Team Param Gadget b) (values : Gadget → E) :
    (t.renumber teams params).coefficient values = t.coefficient values := by
  unfold coefficient
  apply Finset.prod_congr rfl
  intro g _
  exact congrArg (fun a : ℕ => values g ^ a) (teams.symm.sum_comp (fun i => t.counts i g))

end Tally

/-- The physical expansion, in the exact team and parameter coordinates
required by the numbered signed branch and the native subtotal reader. -/
theorem numbered_tally_expansion {Pin Wire Proc Path : Type*}
    [Fintype Wire] [Fintype Proc] [Fintype Path] (k s : ℕ)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (teams : Team ≃ Team') (layout : Proc → Fin (k+1) → InputSlot Pin Wire)
    (pins : Pin → Bool) (values : Gadget → E)
    (t : Path → Tally Team (PairedParameters k s) Gadget b)
    (h : substituted E k s layout pins = ∑ j, monomial (t j).exponents ((t j).coefficient values)) :
    numberedSubstituted E k s ord layout pins =
      ∑ j, monomial ((t j).renumber teams (numberedLabelEquiv ord k s)).exponents
        (((t j).renumber teams (numberedLabelEquiv ord k s)).coefficient values) := by
  simp only [Tally.renumber_exponents, Tally.renumber_coefficient]
  exact numberedSubstituted_expand k s ord layout pins _ _ h

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalCubeHost

/-! # The ordinary field sum after packet substitution in a placed cell network

Each branch uses the actual crossing-cable enumeration. Its bits occupy
disjoint intervals in the padded bins of ordered cell labels. A summand
retains every private bit, singleton, independently opened end, cube
selector, and internal cube wire. The public declaration is then uniquely
determined by these selectors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Crossing Cube Cube.Physical Diagonal.CellEntries MvPolynomial
open scoped BigOperators Classical
set_option synthInstance.maxSize 1024
set_option maxRecDepth 6000

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits} {F : Type*} [CommRing F]

/-- The packet layout of one selected geometry history. The bin capacity
bound makes the real directory into an injection into the padded slots. -/
structure FieldPacketPlan (N : Network D P bits) (F : Type*) [CommRing F] where
  /-- The actual cells containing the host tensor sites. -/
  Cell : Type
  finiteCell : Fintype Cell
  decEqCell : DecidableEq Cell
  /-- The cell containing each site. -/
  cell : N.Site → Cell
  /-- The cube has one more direction than this index. -/
  dimension : ℕ
  /-- Number of available symbols in each coordinate. -/
  alphabet : ℕ
  /-- Number of blocks per oriented bin. -/
  blocks : ℕ
  /-- Number of demand bits in each parallel copy. -/
  bitWidth : ℕ
  /-- Number of copies in a demand block. -/
  copies : ℕ
  /-- Number of base alternatives used by the cube selector. -/
  alternatives : ℕ
  /-- Supply wire parameter of the cube tables. -/
  supply : ℕ
  /-- Publicly enumerated crossing cables. -/
  count : ℕ
  /-- Public row order of the surviving crossing cables. -/
  order : N.CrossingEdge cell ≃ Fin count
  /-- Product label of each cell. -/
  label : Cell → Label (dimension+1) alphabet
  capacity : ∀ u, load (cablePair order (crossSrc N cell) (crossDst N cell) label)
    (crossWidth N cell ∘ order.symm) u ≤ blocks*(copies*bitWidth)
  /-- Each packet uses its actual scalar table. -/
  table : Packet dimension alphabet blocks → TableEntry dimension bitWidth copies alternatives supply → F
  valid : ∀ i, ValidTables (table i)

attribute [instance] FieldPacketPlan.finiteCell FieldPacketPlan.decEqCell

namespace FieldPacketPlan

variable (L : FieldPacketPlan N F)

/-- The actual slot of an original crossing bit. -/
def slot := packedSlotEmbedding N L.cell L.order L.label L.blocks (L.copies*L.bitWidth) L.capacity

/-- The exact fully assigned post-packet term. -/
abbrev Path := Physical.Path N L.cell L.dimension L.alphabet L.blocks L.bitWidth L.copies L.alternatives L.supply

/-- The public encoded grouping coordinate and all directional row lengths. -/
abbrev Declaration := Broadcast L.dimension L.alphabet
  (declarationCap L.dimension L.alphabet L.blocks L.bitWidth L.copies L.supply)

/-- One ordinary field-valued table entry contributes its scalar once. -/
noncomputable def scalarTags (T : N.Tables F) : N.Tables (Entry Empty F) :=
  fun v a x => gadget (T v a x)

private noncomputable def scalarEval : MvPolynomial Empty F →+* F :=
  eval Empty.elim

/-- Product of the host cell entries and every selected cube table entry,
including the two real zero pins on each unused bin position. -/
noncomputable def weight (T : N.Tables F) (x : Ports bits) (a : L.Path) : F :=
  scalarEval (interpret id (pathTag N L.cell L.slot (scalarTags T) x L.table a))

/-- The complete cube term sum equals the original host tensor at every input. -/
theorem value_eq_sum (T : N.Tables F) (x : Ports bits) :
    N.value T x = ∑ a : L.Path, L.weight T x a := by
  let tags := scalarTags T
  have he := value_eq_physical_paths N L.cell L.slot tags x L.table (id : F → F) L.valid
  have h := congrArg (scalarEval (F := F)) he
  simpa only [Network.value, Network.read, tags, scalarTags, scalarEval, interpret_gadget, id_eq,
    map_sum, map_prod, eval_C, weight] using h

/-- The public grouping declaration which the original row checks accept. -/
def declaration (a : L.Path) : L.Declaration :=
  broadcast L.bitWidth L.supply (pathSelectors N L.cell a)

/-- A physical declaration passes exactly at the value forced by the
assigned packet selectors. -/
theorem passes_iff (a : L.Path) (r : L.Declaration) :
    passesBroadcast L.bitWidth L.supply (pathSelectors N L.cell a) r ↔ r = L.declaration a :=
  passesBroadcast_iff ..

/-- Adding the actual checked public word array to a term preserves its
multiplicity, even when the interpreted field value vanishes. -/
def declaredEquiv : L.Path ≃ {v : L.Declaration × L.Path //
    passesBroadcast L.bitWidth L.supply (pathSelectors N L.cell v.2) v.1} where
  toFun a := ⟨(L.declaration a,a),(L.passes_iff ..).mpr rfl⟩
  invFun v := v.val.2
  left_inv _ := rfl
  right_inv v := Subtype.ext (Prod.ext ((L.passes_iff ..).mp v.property).symm rfl)

end FieldPacketPlan
end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryAllWordProjection

/-! # Projections of compiled history frames on all input and guess words

The retained state and the subtree validity bit agree even when a local
profile or an earlier child's profile fails its guard.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0096 (leafFrames)

variable {k b : ℕ} {W V G : ℕ → Type}
    [∀ j, Fintype (W j)] [∀ j, Fintype (V j)] [∀ j, Fintype (G j)]

/-- Every local state projection commutes with the retained word and the validity
wire on arbitrary child states and arbitrary local profile guesses. -/
def StepsProject (pick : ∀ j, V j → W j) (aug : Steps k b W G) (plain : Steps k b V G) : Prop :=
  ∀ j hj (x : LocalPins k (W j) (G j) → Bool) (r : Result (V (j+1))),
    (aug j hj).eval x (Sum.map (pick (j+1)) id r) =
      (plain j hj).eval (x ∘ Sum.map (Prod.map id (pick j)) id) r

/-- Correspondence of two arrays of leaf frames in the original row-major tree. -/
def LeavesProject {U Z : Type*} (rel : U → Z → Prop) : (n : ℕ) → Leaves k U n → Leaves k Z n → Prop
  | 0, u, z => rel u z
  | n+1, u, z => ∀ i, LeavesProject rel n (u i) (z i)

variable {σ τ : Type*} [Fintype σ] [Fintype τ]
    {pick : ∀ j, V j → W j} {aug : Steps k b W G} {plain : Steps k b V G}

/-- The retained output and the physical validity bit of the entire tree
are preserved on every choice string, including malformed ones. The two
initial frames can read different input domains. -/
theorem StepsProject.tree (project : StepsProject pick aug plain) (n : ℕ) (hn : n ≤ b)
    (fs : Leaves k (Frame σ (W 0)) n) (gs : Leaves k (Frame τ (V 0)) n)
    (x : σ → Bool) (y : τ → Bool)
    (leaves : LeavesProject (fun (f : Frame σ (W 0)) (h : Frame τ (V 0)) => f.eval x ∘ pick 0 = h.eval y) n fs gs)
    (g : Slot k G n → Bool) :
    output aug n hn fs x g ∘ pick n = output plain n hn gs y g ∧
      flag aug n hn fs x g = flag plain n hn gs y g := by
  induction n with
  | zero =>
    have initial : (fs : Frame σ (W 0)).eval x ∘ pick 0 = (gs : Frame τ (V 0)).eval y := leaves
    exact ⟨(congrArg (fun f => f ∘ pick 0) (output_zero aug fs x g)).trans
      (initial.trans (output_zero plain gs y g).symm), (flag_zero aug fs x g).trans (flag_zero plain gs y g).symm⟩
  | succ n ih =>
    have children (i : Fin k) := ih (by omega) (fs i) (gs i) (leaves i) (childGuess g i)
    have inputs : localInput aug n hn fs x g ∘ Sum.map (Prod.map id (pick n)) id =
        localInput plain n hn gs y g := by
      funext z
      cases z with
      | inl z => exact congrFun (children z.1).1 z.2
      | inr z => rfl
    have node (r : Result (V (n+1))) :
        (aug n hn).eval (localInput aug n hn fs x g) (Sum.map (pick (n+1)) id r) =
        (plain n hn).eval (localInput plain n hn gs y g) r :=
      (project n hn _ r).trans (congrArg (fun x => (plain n hn).eval x r) inputs)
    constructor
    · funext z
      change output aug (n+1) hn fs x g (pick (n+1) z) = output plain (n+1) hn gs y g z
      rw [output_succ, output_succ]
      exact node (.inl z)
    · apply Bool.eq_iff_iff.mpr
      rw [flag_succ, flag_succ]
      exact and_congr (forall_congr' fun i => iff_of_eq (congrArg (· = true) (children i).2))
        (iff_of_eq (congrArg (· = true) (node (.inr ()))))

/-- In the outer normalized history the same seed initializer is repeated at
every leaf. Its single pointwise input relation suffices on all profiles. -/
theorem StepsProject.repeatLeaf (project : StepsProject pick aug plain) (n : ℕ) (hn : n ≤ b)
    (f : Frame σ (W 0)) (h : Frame τ (V 0)) (x : σ → Bool) (y : τ → Bool)
    (leaf : f.eval x ∘ pick 0 = h.eval y) (g : Slot k G n → Bool) :
    output aug n hn (repeatLeaf k f n) x g ∘ pick n = output plain n hn (repeatLeaf k h n) y g ∧
      flag aug n hn (repeatLeaf k f n) x g = flag plain n hn (repeatLeaf k h n) y g := by
  apply project.tree
  clear g hn
  induction n with
  | zero => exact leaf
  | succ n ih => exact fun _ => ih

/-- Projecting a flattened epoch preserves every compiled state bit and the
flag for every original input, without a precondition on the guess word. -/
theorem StepsProject.flatEpoch (project : StepsProject pick aug plain)
    (x : LocalPins (k^b) (W 0) (Slot k G b) → Bool) (r : Result (V b)) :
    (flatEpoch aug).eval x (Sum.map (pick b) id r) =
      (flatEpoch plain).eval (x ∘ Sum.map (Prod.map id (pick 0)) id) r := by
  let xa : Fin (k^b) × W 0 → Bool := fun j => x (.inl j)
  let xp : Fin (k^b) × V 0 → Bool := fun j => xa (j.1, pick 0 j.2)
  let g : Slot k G b → Bool := fun j => x (.inr j)
  have mapped {U Z : Type} (rel : U → Z → Prop) (t : ℕ)
      (u : Fin (k^t) → U) (z : Fin (k^t) → Z) (all : ∀ i, rel (u i) (z i)) :
      LeavesProject rel t (leavesEquiv k U t u) (leavesEquiv k Z t z) := by
    induction t with
    | zero => exact all 0
    | succ t ih => exact fun i => ih (fun j => u (copyIndex k t (i,j))) (fun j => z (copyIndex k t (i,j))) (fun _ => all _)
  have leaves : LeavesProject (fun (f : Frame (Fin (k^b) × W 0) (W 0)) (h : Frame (Fin (k^b) × V 0) (V 0)) =>
      f.eval xa ∘ pick 0 = h.eval xp) b (leafFrames k b (W 0)) (leafFrames k b (V 0)) := by
    unfold leafFrames
    apply mapped
    intro i
    funext z
    exact (Frame.initial_eval _ xa (pick 0 z)).trans (Frame.initial_eval (fun v : V 0 => (i,v)) xp z).symm
  have all := project.tree b le_rfl _ _ xa xp leaves g
  have left : Sum.elim xa g = x := by funext z; cases z <;> rfl
  have right : Sum.elim xp g = x ∘ Sum.map (Prod.map id (pick 0)) id := by funext z; cases z <;> rfl
  cases r with
  | inl v =>
    have hv := congrFun all.1 v
    simpa only [Function.comp_apply, output, left, right, PackedHistoryCircuit.flatEpoch, Sum.map_inl] using hv
  | inr v =>
    cases v
    simpa only [flag, left, right, PackedHistoryCircuit.flatEpoch, Sum.map_inr, id_eq] using all.2

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedNetworkParameters

/-! # Parameters of the representation returned by the signed writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressPhysical

open Lean Meta Elab Term

/-- Read a named parameter of the actual address representation, retaining the
cable embedding at the writer's physical width and the same field assignment. -/
elab "issuedNetworkField%" proof:term:max key:ident : term => do
  let represented ← elabTerm proof none
  let some ty ← whnfUntil (← inferType represented) ``Represents
    | throwErrorAt proof "expected a proof that the writer fields represent the network"
  let declaration ← getConstInfo ``Represents
  forallTelescope declaration.type fun parameters _ => do
    for parameter in parameters, value in ty.getAppArgs do
      if (← parameter.fvarId!.getUserName) == key.getId.eraseMacroScopes then
        return value
    throwErrorAt key "unknown parameter of the address representation"

end Packing.CellAddressPhysical

end BorderVNP
end Computability
end OAI

end
