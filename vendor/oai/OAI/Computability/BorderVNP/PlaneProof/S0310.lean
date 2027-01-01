module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0299
public import OAI.Computability.BorderVNP.PlaneProof.S0173
public import OAI.Computability.BorderVNP.PlaneProof.S0047
public import OAI.Computability.BorderVNP.PlaneProof.S0101
public import OAI.Computability.BorderVNP.PlaneProof.S0270
public import OAI.Computability.BorderVNP.PlaneProof.S0249
public import OAI.Computability.BorderVNP.PlaneProof.S0205
public import OAI.Computability.BorderVNP.PlaneProof.S0242
public import OAI.Computability.BorderVNP.PlaneProof.S0130
public import OAI.Computability.BorderVNP.PlaneProof.S0300
public import Mathlib.Data.List.NodupEquivFin
public import OAI.Computability.BorderVNP.PlaneProof.S0290
public import OAI.Computability.BorderVNP.PlaneProof.S0238

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISACellControlRows

/-! # Native cell headers for the weighted sidecar scan and supplemental descriptor writer

The six-word sidecar header is available before any private report multiplicity
is read. Its two range ends refer to the true sorted original-bundle array.
The companion four-word row names the supplemental stream, counters and merged
record count. Both arrays use exactly the task builder's global ownership order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellControlRows

open TypedTaskBuilder Packing.Directory.ISA VPVNP.BurstRAM

/-- Fixed scalar header fields, supplementing the base task-builder allocation. -/
structure Layout extends TypedTaskBuilder.Layout where
  /-- Number of grouped live port rows before the per-cell private end column. -/
  ports : ℕ
  /-- Pointer in frame word 65 to those two-word live port rows. -/
  live : ℕ
  /-- Compact four-word supplemental control table. -/
  four : ℕ
  /-- Per-cell supplemental stream arena. -/
  supplemental : ℕ
  /-- Reserved supplemental stream words per cell. -/
  stride : ℕ
  /-- Two actual counters per cell, record count followed by encoded word count. -/
  counters : ℕ
  /-- One scratch word per cell for the merged count. -/
  merged : ℕ
  /-- Actual length of the uniform public list of gadget subtotal address vectors. -/
  reportWords : ℕ
  /-- Compact six-word original-site sidecar header table. -/
  six : ℕ
  /-- True first and past bundle ordinals per global cell from the public geometry sort. -/
  ranges : ℕ

/-- Four operands for the sparse typed packet supplemental writer. -/
def Layout.rowFour (l : Layout) (c : ℕ) : List ℕ :=
  [l.supplemental+l.stride*c,l.counters+2*c,l.merged+c,l.reportWords]

/-- Six operands for the actual owned-cell original-bundle scan. -/
def Layout.rowSix (l : Layout) (mem : ℕ → ℕ) (c : ℕ) : List ℕ :=
  [c,mem (l.banks+2*c+1),mem (l.offsets+2*l.cables+c),mem (l.live+2*l.ports+c),
    mem (l.ranges+2*c),mem (l.ranges+2*c+1)]

/-- Public outer and indirect fields read by the fused producer. -/
structure Layout.Fields (l : Layout) (mem : ℕ → ℕ) : Prop where
  /-- Ownership, real cell directory, and placement array pointers. -/
  frame : mem l.frame=l.team ∧ mem (l.frame+15)=l.cells ∧ mem (l.frame+72)=l.banks ∧
    mem (l.frame+87)=l.offsets ∧ mem (l.frame+7)=l.cables ∧ mem (l.frame+65)=l.live ∧
    mem (l.frame+1)*mem (l.frame+67)=l.ports ∧ mem (l.frame+92)=l.control
  /-- Frame-92 header words 11 through 18. -/
  control : mem (l.control+11)=l.four ∧ mem (l.control+12)=l.supplemental ∧
    mem (l.control+13)=l.stride ∧ mem (l.control+14)=l.counters ∧ mem (l.control+15)=l.merged ∧
    mem (l.control+16)=l.reportWords ∧ mem (l.control+17)=l.six ∧ mem (l.control+18)=l.ranges

/-- Physical input words consulted during one global-cell iteration. -/
def Layout.inputs (l : Layout) (c a : ℕ) : Prop :=
  a=l.banks+2*c ∨ a=l.banks+2*c+1 ∨ a=l.offsets+2*l.cables+c ∨ a=l.live+2*l.ports+c ∨
    a=l.ranges+2*c ∨ a=l.ranges+2*c+1

/-- Address spans written by the two compact control tables or their common count. -/
def Layout.outputs (l : Layout) (a : ℕ) : Prop :=
  (l.four ≤ a ∧ a < l.four+4*l.cells) ∨ (l.six ≤ a ∧ a < l.six+6*l.cells) ∨ a=l.frame+90

/-- Word bounds and disjoint live memory ranges. -/
structure Layout.Room (l : Layout) (w : ℕ) : Prop where
  /-- The two true scalar headers. -/
  frame : l.frame+112 < 2^w ∧ l.control+19 < 2^w
  /-- End of the four live input arrays. -/
  input : l.banks+2*l.cells < 2^w ∧ l.offsets+2*l.cables+l.cells < 2^w ∧
    l.live+2*l.ports+l.cells < 2^w ∧ l.ranges+2*l.cells < 2^w
  /-- End of the two returned tables. -/
  result : l.four+4*l.cells < 2^w ∧ l.six+6*l.cells < 2^w
  /-- Reserved supplement, counter, and merged-count addresses. -/
  fields : l.supplemental+l.stride*l.cells < 2^w ∧ l.counters+2*l.cells < 2^w ∧ l.merged+l.cells < 2^w
  /-- Reads of live control data never alias the two populated output arrays. -/
  inputApart : ∀ c < l.cells, ∀ a, l.inputs c a → ¬l.outputs a
  /-- Compact tables are disjoint and lie after the frame. -/
  outputApart : (l.four+4*l.cells ≤ l.six ∨ l.six+6*l.cells ≤ l.four) ∧ l.frame+112 ≤ l.four ∧ l.frame+112 ≤ l.six

/-- Memory after processing the cells before the cursor. -/
def Layout.image (l : Layout) (mem : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => mem
  | c+1 =>
    if l.owner mem c=l.team then
      let j := l.before mem c
      let z := putNat (l.image mem c) (l.six+6*j) (l.rowSix mem c)
      putNat z (l.four+4*j) (l.rowFour c)
    else l.image mem c

/-- The common populated count is written into frame word 90. -/
def Layout.published (l : Layout) (mem : ℕ → ℕ) : ℕ → ℕ :=
  Function.update (l.image mem l.cells) (l.frame+90) (l.before mem l.cells)

private def indirect (r : Reg) (k : Word 8) : Code :=
  .block [.constant 63 k,.binary .add 62 61 63,.load r 62]

/-- Fetch the shared bases and initialize the global and compact ordinals. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 4,.constant 4 6,
  readFrame 5 62 63 0,readFrame 6 62 63 15,readFrame 7 62 63 72,
  readFrame 8 62 63 87,readFrame 60 62 63 7,.binary .mul 60 2 60,.binary .add 8 8 60,
  readFrame 9 62 63 65,readFrame 59 62 63 1,readFrame 60 62 63 67,.binary .mul 60 59 60,
  .binary .mul 60 2 60,.binary .add 9 9 60,
  readFrame 61 62 63 92,indirect 10 18,indirect 11 11,indirect 12 12,indirect 13 13,
  indirect 14 14,indirect 15 15,indirect 16 16,indirect 17 17,.copy 18 0,.copy 19 0]

/-- Read the real cell, its range of original bundles, and the four fixed supplemental operands. -/
def gather : Code := .block [
  .copy 22 18,.binary .mul 32 2 18,.binary .add 33 7 32,.load 21 33,
  .binary .add 33 33 1,.load 23 33,.binary .add 33 8 18,.load 24 33,.binary .add 33 9 18,.load 25 33,
  .binary .add 33 10 32,.load 26 33,.binary .add 33 33 1,.load 27 33,
  .binary .mul 28 13 18,.binary .add 28 12 28,.binary .add 29 14 32,.binary .add 30 15 18,.copy 31 16]

/-- Set the current compact output cursor and copy one fixed group of fields. -/
def pushAt (stride base : Reg) (rs : List Reg) : Code :=
  .seq (.block [.binary .mul 20 stride 19,.binary .add 20 base 20]) (pushWords rs)

/-- Write both compact owned rows, advancing the local cursor once. -/
def emit : Code :=
  .seq (pushAt 4 17 [22,23,24,25,26,27]) (.seq (pushAt 3 11 [28,29,30,31]) (.binary .add 19 19 1))

/-- One iteration always advances its public cell cursor. -/
def commit : Code := .seq (.ifEq 21 5 emit .nop) (.binary .add 18 18 1)

/-- One gather followed by the ownership branch. -/
def body : Code := .seq gather commit

/-- Return the actual compact owned-cell count to the shared frame. -/
def finish : Code := .block [.publicWord 62 0,.constant 63 90,.binary .add 62 62 63,.store 62 19]

/-- Complete deterministic pre-sidecar producer. -/
def program : Code := .seq setup (.seq (.whileLt 18 6 body) finish)

/-- The nineteen controls and the compact row count in the twenty low registers. -/
def Layout.regValue (l : Layout) (i j : ℕ) (r : Reg) : ℕ :=
  [0,1,2,4,6,l.team,l.cells,l.banks,l.offsets+2*l.cables,l.live+2*l.ports,l.ranges,
    l.four,l.supplemental,l.stride,l.counters,l.merged,l.reportWords,l.six,i,j].getD r.val 0

/-- Low registers at a global-cell boundary. -/
def Layout.Ready (l : Layout) (i j : ℕ) (z : NatState) : Prop :=
  ∀ r : Reg, r.val < 20 → z.reg r=l.regValue i j r

end RoutingISA.CellControlRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATypedTaskOwnership

/-! # Compact local task ordinals and the full set of owned cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open scoped Classical

variable (l : Layout) (mem : ℕ → ℕ)

/-- Global cells owned by the executing team. -/
abbrev Owned := {c : Fin l.cells // l.owner mem c.val=l.team}

/-- Map a global owned cell to its native local task-table position. -/
noncomputable def ownedOrder : Owned l mem ≃ Fin (l.before mem l.cells) :=
  let f (c : Owned l mem) : Fin (l.before mem l.cells) :=
    ⟨l.before mem c.val.val,l.before_strict mem c.val.isLt c.property⟩
  Equiv.ofBijective f ⟨by
    intro a b h
    have he : l.before mem a.val.val = l.before mem b.val.val := congrArg Fin.val h
    apply Subtype.ext; apply Fin.ext
    rcases lt_trichotomy a.val.val b.val.val with h|h|h
    · have := l.before_strict mem h a.property; omega
    · exact h
    · have := l.before_strict mem h b.property; omega,
    by intro j; obtain ⟨c,hc,ho,hj⟩ := l.before_surjective mem j.isLt; exact ⟨⟨⟨c,hc⟩,ho⟩,Fin.ext hj⟩⟩

/-- The global cell referred to by a task of the compact local scan. -/
noncomputable def globalCell (j : ℕ) : ℕ :=
  if h : j < l.before mem l.cells then ((ownedOrder l mem).symm ⟨j,h⟩).val.val else 0

/-- Within the true table each decoded cell is owned and has precisely the requested local ordinal. -/
theorem global_spec {j : ℕ} (hj : j < l.before mem l.cells) :
    globalCell l mem j < l.cells ∧ l.owner mem (globalCell l mem j)=l.team ∧
      l.before mem (globalCell l mem j)=j := by
  rw [globalCell,dite_eq_left hj]
  let u := (ownedOrder l mem).symm ⟨j,hj⟩
  exact ⟨u.val.isLt,u.property,congrArg Fin.val ((ownedOrder l mem).apply_symm_apply ⟨j,hj⟩)⟩

/-- Every owned global cell points back to its unique emitted task row. -/
theorem global_at {c : ℕ} (hc : c < l.cells) (ho : l.owner mem c=l.team) :
    globalCell l mem (l.before mem c)=c := by
  let u : Owned l mem := ⟨⟨c,hc⟩,ho⟩
  rw [globalCell,dite_eq_left (l.before_strict mem hc ho)]
  exact congrArg (fun v : Owned l mem => v.val.val) ((ownedOrder l mem).symm_apply_apply u)

/-- Exact per-team work, data lengths, or other additive charges reindexed by global owner. -/
theorem sum_owned {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    (∑ j : Fin (l.before mem l.cells), f (globalCell l mem j.val)) =
      ∑ c : Fin l.cells, if l.owner mem c.val=l.team then f c.val else 0 := by
  rw [← (ownedOrder l mem).sum_comp]
  have he (u : Owned l mem) : globalCell l mem ((ownedOrder l mem) u).val = u.val.val :=
    global_at l mem u.val.isLt u.property
  simp only [he]
  rw [← Finset.sum_filter,Finset.sum_subtype (p := fun c : Fin l.cells => l.owner mem c.val=l.team) _
    (fun _ => by simp) (fun c => f c.val)]

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATypedTaskStep

/-! # Native memory stores and the ownership branch of one cell task -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM Packing.Directory.ISA

private theorem pushEval (rs : List Reg) (pub : Arg → ℕ) (z : NatState) (a : ℕ)
    (one : z.reg 1=1) (ptr : z.reg 20=a) (apart : ∀ r ∈ rs, r ≠ 20) :
    (pushWords rs).fixedEval pub z =
      ⟨Function.update z.reg 20 (a+rs.length),putNat z.mem a (rs.map z.reg)⟩ := by
  induction rs generalizing a z with
  | nil =>
    simp only [pushWords,Code.fixedEval,Code.evalNat,List.length_nil,Nat.add_zero,List.map_nil,putNat,← ptr,
      Function.update_eq_self]
  | cons r rs ih =>
    let z' : NatState := ⟨Function.update z.reg 20 (a+1),Function.update z.mem a (z.reg r)⟩
    have hmap : rs.map z'.reg = rs.map z.reg := by
      apply List.map_congr_left
      intro v hv
      exact Function.update_of_ne (apart v (List.mem_cons_of_mem r hv)) ..
    have h := ih z' (a+1) (by simp [z',one]) (by simp [z'])
      (fun v hv => apart v (List.mem_cons_of_mem _ hv))
    rw [hmap] at h
    simp only [pushWords,Code.fixedEval,Code.evalNat,addressOp,one,ptr,List.length_cons,List.map_cons,putNat]
    simpa only [z',Function.update_idem,Nat.add_right_comm a 1 rs.length,Nat.add_assoc] using h

private theorem pushSafe (rs : List Reg) (pub : Arg → ℕ) (z : NatState) (w : ℕ)
    (one : z.reg 1=1) (room : z.reg 20+rs.length < 2^w) : (pushWords rs).fixedSafe w pub z := by
  induction rs generalizing z with
  | nil => trivial
  | cons r rs ih =>
    let z' : NatState := ⟨Function.update z.reg 20 (z.reg 20+1),Function.update z.mem (z.reg 20) (z.reg r)⟩
    have h := ih z' (by simp [z',one]) (by simpa [z',Nat.add_assoc,Nat.add_comm 1] using room)
    simp only [pushWords,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,Code.evalNat,addressOp,addressOpFits,one,true_and]
    exact ⟨by simp only [List.length_cons] at room; omega,h⟩

private theorem ready_update (l : Layout) (i j k : ℕ) (z : NatState) (hr : l.Ready i j z)
    (out : NatState) (ht : ∀ r : Reg, r.val < 20 → r ≠ 18 → r ≠ 19 → out.reg r=z.reg r)
    (hi : out.reg 18=i+1) (hj : out.reg 19=k) : l.Ready (i+1) k out := by
  intro r hh
  by_cases a : r=18
  · subst r
    exact hi
  by_cases b : r=19
  · subst r
    exact hj
  rw [ht r hh a b,hr r hh]
  rcases r with ⟨r,rr⟩
  change r < 20 at hh
  interval_cases r <;> first | rfl | contradiction

private abbrev seven : List Reg := [24,25,26,27,28,29,30]

private def writeOwner (l : Layout) (original : ℕ → ℕ) (i : ℕ) (z : NatState) : NatState :=
  ⟨z.reg,Function.update z.mem (l.call i) (l.owner original i)⟩

private def afterEmit (l : Layout) (original : ℕ → ℕ) (i j : ℕ) (z : NatState) : NatState :=
  let a := l.tasks+7*j
  ⟨Function.update (Function.update z.reg 20 (a+7)) 19 (j+1),putNat z.mem a (l.row original i)⟩

private theorem emit_eval (l : Layout) (original : ℕ → ℕ) (pub : Arg → ℕ)
    (i j : ℕ) (z : NatState) (h : l.Gathered original i j z) (own : l.owner original i=l.team) :
    emit.fixedEval pub z = afterEmit l original i j z := by
  have one : z.reg 1=1 := h.ready 1 (by decide)
  have cursor : z.reg 19=j := h.ready 19 (by decide)
  have push := pushEval seven pub z (l.tasks+7*j) one h.next (by decide)
  rw [show seven.map z.reg = l.row original i from h.fields own] at push
  change (Code.binary .add 19 19 1).fixedEval pub ((pushWords seven).fixedEval pub z) = _
  rw [push]
  simp (config := {decide:=true}) [Code.fixedEval,Code.evalNat,addressOp,afterEmit,seven,one,cursor]

private theorem emit_safe {w : ℕ} (l : Layout) (original : ℕ → ℕ) (pub : Arg → ℕ)
    (i j : ℕ) (z : NatState) (h : l.Gathered original i j z) (fit : l.tasks+7*j+7 < 2^w) :
    emit.fixedSafe w pub z := by
  have one : z.reg 1=1 := h.ready 1 (by decide)
  have cursor : z.reg 19=j := h.ready 19 (by decide)
  have push := pushEval seven pub z (l.tasks+7*j) one h.next (by decide)
  change (pushWords seven).fixedSafe w pub z ∧
    (Code.binary .add 19 19 1).fixedSafe w pub ((pushWords seven).fixedEval pub z)
  refine ⟨pushSafe seven pub z w one (by change z.reg 20+7 < _; rwa [h.next]),?_⟩
  rw [push]
  simp (config := {decide:=true}) [Code.fixedSafe,Code.safeReadOnly,addressOpFits,one,cursor]
  omega

private theorem commit_effect {w : ℕ} (l : Layout) (original : ℕ → ℕ) (room : l.Room original w)
    (pub : Arg → ℕ) (i : ℕ) (hi : i < l.cells) (z : NatState)
    (hg : l.Gathered original i (l.before original i) z) (hm : z.mem=l.image original i) :
    commitRow.fixedSafe w pub z ∧
    l.Ready (i+1) (l.before original (i+1)) (commitRow.fixedEval pub z) ∧
    (commitRow.fixedEval pub z).mem=l.image original (i+1) := by
  let j := l.before original i
  let u := writeOwner l original i z
  have hu : (Code.store 30 21).fixedEval pub z = u := by simp only [Code.fixedEval,hg.call,hg.owner,u,writeOwner]
  have gu : l.Gathered original i j u := ⟨hg.ready,hg.next,hg.owner,hg.fields,hg.call⟩
  let branch : Code := .ifEq 21 4 emit .nop
  let v := branch.fixedEval pub u
  have own : u.reg 21=l.owner original i := hg.owner
  have team : u.reg 4=l.team := hg.ready 4 (by decide)
  have idx : u.reg 18=i := hg.ready 18 (by decide)
  have cur : u.reg 19=j := hg.ready 19 (by decide)
  have one : u.reg 1=1 := hg.ready 1 (by decide)
  have ev : v = if l.owner original i=l.team then afterEmit l original i j u else u := by
    change (if u.reg 21=u.reg 4 then emit.fixedEval pub u else (Code.nop.fixedEval pub u)) = _
    rw [own,team]
    split
    · exact emit_eval l original pub i j u gu (by assumption)
    · rfl
  have hj := l.before_le original i
  have fits : l.tasks+7*j+7 < 2^w := by change l.tasks+7*l.before original i+7 < _; have := room.tasks; omega
  have sb : branch.fixedSafe w pub u := by
    change (if u.reg 21=u.reg 4 then emit.fixedSafe w pub u else Code.nop.fixedSafe w pub u)
    rw [own,team]; split
    · exact emit_safe l original pub i j u gu fits
    · trivial
  have keep (r : Reg) (h19 : r ≠ 19) (h20 : r ≠ 20) : v.reg r=u.reg r := by
    rw [ev]
    split <;> simp [afterEmit,h19,h20]
  have idx' := (keep 18 (by decide) (by decide)).trans idx
  have one' := (keep 1 (by decide) (by decide)).trans one
  have last : v.reg 19=l.before original (i+1) := by
    rw [ev,Layout.before]
    split <;> simp [afterEmit,cur,j]
  have mv : v.mem=l.image original (i+1) := by
    rw [ev,Layout.image]
    split <;> simp [afterEmit,u,writeOwner,hm,j]
  have fin : commitRow.fixedEval pub z = ⟨Function.update v.reg 18 (i+1),v.mem⟩ := by
    change (Code.binary .add 18 18 1).fixedEval pub
      (branch.fixedEval pub ((Code.store 30 21).fixedEval pub z)) = _
    rw [hu]
    change (Code.binary .add 18 18 1).fixedEval pub v = _
    simp only [Code.fixedEval,Code.evalNat,addressOp,idx',one']
  have safe : commitRow.fixedSafe w pub z := by
    change True ∧ branch.fixedSafe w pub ((Code.store 30 21).fixedEval pub z) ∧
      (Code.binary .add 18 18 1).fixedSafe w pub (branch.fixedEval pub ((Code.store 30 21).fixedEval pub z))
    rw [hu]
    refine ⟨trivial,sb,?_⟩
    change v.reg 18 + v.reg 1 < 2^w
    rw [idx',one']; have := room.calls; omega
  rw [fin]
  refine ⟨safe,ready_update l i j _ u gu.ready _ ?_ ?_ ?_,mv⟩
  · intro r rr h18 h19
    have h20 : r ≠ 20 := fun e => by subst r; exact (by decide : ¬ (20 : Reg).val < 20) rr
    exact (Function.update_of_ne h18 ..).trans (keep r h19 h20)
  · change Function.update v.reg (18 : Reg) (i+1) 18 = i+1
    simp
  · change Function.update v.reg (18 : Reg) (i+1) 19 = l.before original (i+1)
    rw [Function.update_of_ne (by decide : (19 : Reg) ≠ 18)]
    exact last

/-- One actual iteration writes the public owner and conditionally adds one typed task.
Only source addresses of the current cell need to agree with the original memory. -/
theorem body_step {w : ℕ} (l : Layout) (original : ℕ → ℕ) (room : l.Room original w)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (i : ℕ) (hi : i < l.cells) (s : Bank w) (m : Memory w)
    (hr : l.Ready i (l.before original i) (.ofWords s m)) (hm : readings m = l.image original i) :
    BoundedRun pub mac body s m body.slots (fun z =>
      l.Ready (i+1) (l.before original (i+1)) z ∧ z.mem=l.image original (i+1)) := by
  let j := l.before original i
  let z := NatState.ofWords s m
  have hs : l.Reads original z.mem i := by
    intro a ha; change readings m a=original a
    rw [hm]; exact l.image_input original room hi.le hi ha
  have safe := gather_safe l original room (readings pub) i j z hi (l.before_le original i) hr hs
  have first := (gather.runFixed pub mac s m safe).mono le_rfl (fun out eqn => eqn ▸
    gather_eval l original (readings pub) i j z hr hs)
  apply first.seq
  rintro t mt ⟨hg,hmem⟩
  have h := commit_effect l original room (readings pub) i hi (.ofWords t mt) hg (hmem.trans hm)
  exact (commitRow.runFixed pub mac t mt h.1).mono le_rfl (fun out eqn => eqn ▸ h.2)

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATypedHistoryBounds

/-! # Resource bounds for every chronological prepared cell path

All branch choices are made inside a private clocked table. Each owned row probes
its own published length. Preparing the table adds only ordinary RAM instructions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM CellDispatch CellMacro.Generator CompactMachine

private theorem choice_length {Q : Type*} {d : ℕ} {P : TeamPrivateTape.Table Q d}
    {n q t bs out u} (run : TeamPrivateFragment.Run P n q t bs out u) : bs.length ≤ n := by
  induction run with
  | stop => exact le_rfl
  | one _ _ ih => exact Nat.le_succ_of_le ih
  | two _ _ _ ih => exact Nat.succ_le_succ ih

private theorem scan_bounds {w n : ℕ} (gen : Fragment IO) (routines : TeamOpcode.Macros w 8)
    (f : Frame) (m : Memory w) (cap : ∀ i < f.count, (m (f.address i)).val=f.team →
      (m (f.address i+2)).val ≤ TeamScales.width n (1/2)) (i : ℕ) (xs : List (Option Outcome))
    (span : i+xs.length ≤ f.count) (ad : f.Admitted m (install gen n routines) i xs) :
    ∀ e ∈ f.scanTrace m i xs, e.action.extra ≤ TeamScales.width n (1/2) ∧ e.choices.length ≤ n^25 := by
  induction xs generalizing i with
  | nil => simp [Frame.scanTrace,tick,TeamTranscript.Action.extra]
  | cons x xs ih =>
    obtain ⟨valid,rest⟩ := ad
    have hi : i < f.count := by simp at span; omega
    have tail := ih (i+1) (by simp at span; omega) rest
    have head : ∀ e ∈ f.rowTrace m i x, e.action.extra ≤ TeamScales.width n (1/2) ∧ e.choices.length ≤ n^25 := by
      by_cases own : (m (f.address i)).val = f.team
      · rw [Frame.Valid,ite_eq_left own] at valid
        obtain ⟨o,rfl,_,ok⟩ := valid
        rw [install,Function.update_self] at ok
        obtain ⟨p,hp,_⟩ := (execute_iff_unique_path ..).mp ok
        have b : o.1.length ≤ n^25 := by
          rw [← hp.choices]
          exact (choice_length p.run).trans (time_le_of_lt_nativeClock hp.within)
        simp [Frame.rowTrace,tick,loadEvent,Frame.callEvent,Frame.burst,TeamTranscript.Action.extra,b]
        simpa using cap i hi own
      · have empty : x = none := by simpa [Frame.Valid,own] using valid
        subst x
        simp [Frame.rowTrace,tick,loadEvent,TeamTranscript.Action.extra]
    exact fun e he => (List.mem_append.mp he).elim (head e) (tail e)

/-- The full three-word row scan respects the paper's private clock and per-burst cap.
Its charged ticks depend on the true emitted lengths of this team's tasks. -/
theorem directory_within {w table count n : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → Task} {cells : ℕ → CellInput} (gen : Fragment IO) (routines : TeamOpcode.Macros w 8)
    (placed : PlacedRows pub m tasks count n cells)
    (layout : Allocated w table count tasks) (room : ∀ i < count, (tasks i).cell.Room w)
    (control : ControlLayout pub m tasks count) :
    let f := Frame.ofMemory pub m
    let mt := written m tasks count
    ∀ es ∈ f.histories pub mt (choices gen n),
      TeamContraction.Within (17+7*f.count+4*(f.ownedRows mt 0 f.count).length +
        ∑ j ∈ Finset.range count, ((tasks j).cell.burst w).length) (TeamScales.width n (1/2)) (n^25) es := by
  classical
  intro f mt es he
  obtain ⟨xs,hx,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨len,ad⟩ := (Frame.mem_rowProducts (mem_choices gen n routines) ..).mp hx
  have costs := f.directory_charge pub mt (install gen n routines) xs ad
  have all : ∀ e ∈ setupTrace pub mt ++ f.scanTrace mt 0 xs,
      e.action.extra ≤ TeamScales.width n (1/2) ∧ e.choices.length ≤ n^25 := by
    have start : ∀ e ∈ setupTrace pub mt,
        e.action.extra ≤ TeamScales.width n (1/2) ∧ e.choices.length ≤ n^25 := by
      simp [setupTrace,tick,loadEvent,TeamTranscript.Action.extra]
    have scan := scan_bounds gen routines f mt (placed.final_cap layout room control) 0 xs (by omega) ad
    exact fun e he => (List.mem_append.mp he).elim (start e) (scan e)
  refine ⟨?_,fun e he => (all e he).1,fun e he => (all e he).2⟩
  change traceCost _ ≤ _
  rw [costs,len]
  exact Nat.add_le_add_left (placed.total_burst_le layout room control) _

/-- Combining the deterministic typed preparation with every accepted cell history
adds precisely its ordinary-prefix cost to the directory tick allowance. -/
theorem prepared_within {w table count n : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → Task} {cells : ℕ → CellInput} (gen : Fragment IO) (routines : TeamOpcode.Macros w 8)
    (placed : PlacedRows pub m tasks count n cells)
    (layout : Allocated w table count tasks) (room : ∀ i < count, (tasks i).cell.Room w)
    (control : ControlLayout pub m tasks count) {s t : Bank w} {pre : List (TeamRAM.Event w)}
    (prep : Runs pub (install gen n routines) entry s m pre t (written m tasks count)) :
    let f := Frame.ofMemory pub m
    let mt := written m tasks count
    ∀ es ∈ CompactBatch.preparedHistories pre f pub mt (choices gen n),
      TeamContraction.Within (traceCost pre + (17+7*f.count+4*(f.ownedRows mt 0 f.count).length +
        ∑ j ∈ Finset.range count, ((tasks j).cell.burst w).length)) (TeamScales.width n (1/2)) (n^25) es := by
  intro f mt es he
  obtain ⟨tail,ht,rfl⟩ := Finset.mem_map.mp he
  have bounded := directory_within gen routines placed layout room control tail ht
  have prefixBound (e : TeamRAM.Event w) (he : e ∈ pre) :
      e.action.extra ≤ TeamScales.width n (1/2) ∧ e.choices.length ≤ n^25 := by
    have p := prep.deterministic_extra (by decide) e he
    have bits := (prep.unsigned_events (by decide) e he).1
    rw [bits]
    exact ⟨by omega,Nat.zero_le _⟩
  change TeamContraction.Within _ _ _ (pre++tail)
  refine ⟨?_,fun e he => (List.mem_append.mp he).elim (fun hp => (prefixBound e hp).1) (bounded.length e),
    fun e he => (List.mem_append.mp he).elim (fun hp => (prefixBound e hp).2) (bounded.choices e)⟩
  rw [VPVNP.RAMBuckets.cost_append]
  exact Nat.add_le_add_left bounded.cost _

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSubtotalPhysicalCost

/-! # Physical running time for all subtotal descriptors

The native procedure resolves the cell's box tables and emits the prefix
and digit guards for each supplied report. Static one-copy mass bounds its
input and output lengths. Binary field widths and the fixed size of each
factor table control the local computations independently of the cell load.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator

/-- Quadratic output length using only the bit width of the fields. This also
covers global addresses that grow with the stretching parameter. -/
theorem program_output_width (D : Directory) (p : ℕ) {A M V G g L : ℕ}
    (hs : D.StaticBounds A M) (hc : D.CompactFields p V) (hw : V.size+1 ≤ G*L^g) :
    (serialized 8 (D.program p)).length ≤
      (16^4*64^9 * directoryMassCoefficient A * ((10000*3^3 : ℕ).size+6)*G)*(M+1)^2*L^g := by
  have hv : V ≤ 1*(V+2)^1 := by simp
  have h := D.program_serialized_length_le p hs hc hv
  apply h.trans
  calc _ ≤ _*(G*L^g) := Nat.mul_le_mul_left _ hw
       _ = _ := by simp only [Nat.one_add]; ring

private theorem collect_rows (A B j G g C e : ℕ) :
    ∃ K t : ℕ, 0 < K ∧ 0 < t ∧ ∀ (D : Directory) (p M E U V L : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → D.CompactFields p V →
      1 ≤ L → U.size+1 ≤ B*L^j → V.size+1 ≤ G*L^g →
      (∀ i : Fin D.reportedCounts.length, reportRow.meter (D,i.val,D.reportedCounts[i]) ≤ C*(M+1)^62*L^e) →
      (subtotalGuardsStmt (Procedure.identity Typed.directory)).meter D ≤ K*(M+E+1)^63*L^t := by
  let J := max (max j g) e + 1
  let Cin := 300*(8*A+4)*B
  let Cout := 16^4*64^9*directoryMassCoefficient A*((10000*3^3 : ℕ).size+6)*G
  let Q := A+Cin+Cout+C
  obtain ⟨K,hK⟩ := subtotalGuards_meter_of_rows Q 62 J (by decide)
  refine ⟨K+1,J*9,by omega,by dsimp [J]; omega,?_⟩
  intro D p M E U V L hs hm hr hc hL hU hV hrows
  let X := M+E+1
  have hM : M+1 ≤ X := by dsimp [X]; omega
  have hj : j ≤ J := by dsimp [J]; omega
  have hg : g ≤ J := by dsimp [J]; omega
  have he : e ≤ J := by dsimp [J]; omega
  have widen {b d t : ℕ} (hb : b ≤ Q) (ht : t ≤ J) :
      b*(M+1)^d*L^t ≤ Q*X^d*L^J :=
    Nat.mul_le_mul (Nat.mul_le_mul hb (Nat.pow_le_pow_left hM _)) (Nat.pow_le_pow_right hL ht)
  apply (hK D p X L (by omega) hL ?_ ?_ ?_ ?_).trans
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · exact hs.reports.trans (Nat.mul_le_mul (by dsimp [Q]; omega) hM)
  · apply (typed_directory_length D p hr).trans
    have hp := words_length_from_static D p hs hm
    calc _ ≤ 300*((8*A+4)*(M+1)^2)*(B*L^j) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) hU
         _ = Cin*(M+1)^2*L^j := by dsimp [Cin]; ring
         _ ≤ _ := widen (by dsimp [Q]; omega) hj
  · exact (program_output_width D p hs hc hV).trans (widen (by change Cout ≤ Q; dsimp [Q]; omega) hg)
  · exact fun i => (hrows i).trans (widen (by dsimp [Q]; omega) he)

/-- The complete native subtotal pass has degree sixty-three in the local
load. The global identifiers and each individual report enter only through
their binary widths. The constants precede every directory and every order. -/
theorem subtotalGuards_meter_static_width (A T B j G g R k : ℕ) :
    ∃ K t : ℕ, 0 < K ∧ 0 < t ∧ ∀ (D : Directory) (p M E U V L : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → D.CompactFields p V →
      1 ≤ L → U.size+1 ≤ B*L^j → V.size+1 ≤ G*L^g →
      (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) → (∀ bs ∈ D.reportedCounts, bs.length ≤ R*L^k) →
      (subtotalGuardsStmt (Procedure.identity Typed.directory)).meter D ≤ K*(M+E+1)^63*L^t := by
  obtain ⟨C,e,_,_,hr⟩ := reportRow_meter_static_width A T B j R k
  obtain ⟨K,t,hK,ht,h⟩ := collect_rows A B j G g C e
  refine ⟨K,t,hK,ht,fun D p M E U V L hs hm raw hc hL hu hv tables digits =>
    h D p M E U V L hs hm raw hc hL hu hv (fun i => hr D p M U L i hL hs hm raw hu tables digits)⟩

/-- For the contiguous little-endian count bank, the numerical count cap's
bit length gives the report width uniformly, including the zero-width case. -/
theorem subtotalGuards_meter_countFields (A T B j G g R k : ℕ) :
    ∃ K t : ℕ, 0 < K ∧ 0 < t ∧ ∀ (D : Directory) (p M E U V L base gadgets cap : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → D.CompactFields p V →
      1 ≤ L → U.size+1 ≤ B*L^j → V.size+1 ≤ G*L^g → (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      D.reportedCounts = DiagonalTallyCellReports.countFields base gadgets (Nat.clog 2 (cap+1)) →
      cap.size ≤ R*L^k →
      (subtotalGuardsStmt (Procedure.identity Typed.directory)).meter D ≤ K*(M+E+1)^63*L^t := by
  obtain ⟨K,t,hK,ht,h⟩ := subtotalGuards_meter_static_width A T B j G g R k
  refine ⟨K,t,hK,ht,fun D p M E U V L base gadgets cap hs hm hr hc hL hu hv tables layout width =>
    h D p M E U V L hs hm hr hc hL hu hv tables ?_⟩
  intro bs hb
  rw [layout] at hb
  rwa [DiagonalTallyCellReports.countField_length _ _ _ hb, Finish.countWidth_eq]

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryGeometryExecute

/-! # Executing the guarded history and its public row emitter on the real geometry table

The program's active inputs are the profile words delivered by the common header. A returning
trace produces the emitter's actual rows. Every unassigned profile suffix bit and the recursive
validity flag are checked by the gate interpreter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader GeometryAdvice GeometryFrameEncoding
open VerifierNetwork DiagonalResidueRAM

/-- A successful geometry trace, with its address readback, full clock, untouched lower
memory, and unique sequence of physical choices. -/
structure GeometryReturn {w o : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (bank : Bank w) (m : Memory w) (fresh dest clock : ℕ) (output : Fin o → ℕ)
    (trace : List (TeamRAM.Event w)) (after : Bank w) (result : Memory w) : Prop where
  /-- Full fixed native table execution. -/
  run : Runs pub mac reconstruct bank m trace after result
  /-- True ordinary ticks, including stripe delivery and output-word packing. -/
  time : traceCost trace ≤ clock
  /-- Each output address holds the integer value of the selected frame bits. -/
  words : ∀ i, readings result (dest+i.val) = output i
  /-- All earlier allocated words survive. -/
  preserved : ∀ a < fresh, result a = m a
  /-- Ordinary one-tick events with no local choices and total sign positive. -/
  effects : traceCost trace = trace.length ∧ signedWeight trace = 1 ∧ trace.flatMap TeamRAM.Event.choices = []
  /-- The interpreter's chronological trace and its per-event choice lists are unique. -/
  unique : ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,bank⟩ m bits = some fs ↔
    fs = trace ∧ bits = trace.map TeamRAM.Event.choices

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V]
variable {active reserve o b w : ℕ}

/-- The shared geometry input table, selected once before any profile word is received. -/
noncomputable def geometryTable (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fit : active ≤ reserve) (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool) :=
  GeometryFrameEncoding.compile (exportRows history order fit emit) (profilePins x)

/-- Word array produced by the original row emitter on the true terminal state and all the
physical public pins. -/
noncomputable def emittedWords (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fit : active ≤ reserve) (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)
    (word : Fin reserve → Bool) (i : Fin o) : ℕ :=
  ParseBatchSort.value (fun j => emit.eval (Sum.elim (Sum.elim x word)
    (fun v => history.eval (Sum.elim x (readProfile order fit word)) (.inl v))) (i,j))

set_option maxRecDepth 4000 in
/-- Actual public execution iff the active history is valid and all reserved tail words are
zero. The caller's inputs are exactly the boot result and the jointly assigned literal from
its chosen reader site. No populated circuit valuation or decoded table is supplied. -/
theorem checked_geometry_runs {d teams tallyDim : ℕ} {L : Pins.Layout}
    (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w)
    (froom : f.Fits w (pub 0).val) :
    let t := geometryTable history order fit emit x
    let st := Allocation.stripe fresh reserve t.size o b off ell
    let packed := Allocation.packed fresh reserve t.size o b w
    let bits := serialized (packet (w := w) fresh packed t (profileSources f))
    let fs := Allocation.fields old fresh reserve t.size o b off ell
    let ok := validProfile order fit (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word
    JointImage D head free boot st bootBits bits strings team P → rp.extension = fs →
    (pub 0).val+112 ≤ f.dst → f.dst+1+reserve ≤ fresh → b ≤ w → 0 < ell →
    off+ell ≤ f.literal → GeometryOutput.packetCount reserve t.size o b*w ≤ f.processors*ell →
    Allocation.stop fresh reserve t.size o b w < 2^w →
      ((∃ es guesses, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,bank⟩ m guesses = some es) ↔ ok) ∧
      (ok → ∃ es after result, GeometryReturn pub mac bank m fresh (Allocation.dest fresh reserve t.size o b)
        (GeometryAdviceRate.ticks t.size reserve o b w) (emittedWords history order fit emit x word) es after result) := by
  intro t st packed bits fs ok im ext hp hs bw hw lit cap room
  let l := Allocation.output fresh reserve t.size o b w
  let src := profileSources (reserve := reserve) f
  let g := exportRows history order fit emit
  let pins := profilePins (reserve := reserve) x
  let val := Sum.elim x word
  obtain ⟨space,place,input⟩ := profile_geometry_input P f A rp pub m word declarations tally extra claims post
    D head free team boot bootBits strings t fresh off ell old froom im ext hp hs bw hw lit cap room
  have result := frame_execute pub mac bank m f st L P l fresh packed src g pins word froom space place input
  rw [show (fun i => (pins i).elim (Sum.elim word Fin.elim0) id) = val from profilePins_eval x word] at result
  have guard := exportRows_valid history order fit emit x word
  refine ⟨result.1.trans guard,fun valid => ?_⟩
  have hv : g.eval val (.inr ()) = true := guard.mpr valid
  obtain ⟨es,after,out,run,time,words,uniq⟩ := result.2 hv
  have passing : GeometryOutput.validBit t (Sum.elim word Fin.elim0) = true :=
    (GeometryOutput.compiled_valid g pins _).trans ((profilePins_eval x word).symm ▸ hv)
  obtain ⟨ds,z,other,run',_,choices,image⟩ := reconstruct_runs pub mac bank m f st L P l fresh packed src t word
    froom space place input passing
  obtain rfl := ((uniq _ ds).mp run'.execute).1
  obtain ⟨_,rfl,rfl⟩ := run.eq_of_shared_events run' (tail := []) (tail' := []) rfl
  have plain := plain_return reconstruct (by decide) run
  refine ⟨_,_,_,run,time,?_,?_,⟨plain.1,plain.2,choices⟩,uniq⟩
  · intro i
    have eq : (fun j => g.eval val (.inl (i,j))) = _ := funext (fun j => exportRows_bit history order fit emit x word (i,j))
    change (out (l.dest+i.val)).val = _
    rw [words i,eq]
    exact word_val w _ ((ParseBatchSort.value_lt _).trans_le (Nat.pow_le_pow_right (by decide) bw))
  · intro addr h
    have below : addr < l.temp ∧ addr < l.dest ∧ addr < packed ∧ addr < st.dense := by
      dsimp [l,packed,st,Allocation.output,Allocation.packed,Allocation.dense,Allocation.dest,Allocation.temp,Allocation.stripe]; omega
    exact (image.outside addr (Or.inl h) (Or.inl below.2.2.1) (Or.inl below.1) (Or.inl below.2.1)).trans
      (st.image_outside m (Or.inl below.2.2.2))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBundleGroups

/-! # Stable per-cell directory of bottom-bundle headers

The source row index identifies a retained bundle even when several bundles
have identical six-word headers. The prefix counts identify each cell's
half-open interval in the compacted directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open BottomReports

variable {N C : ℕ}

/-- Source ordinals in their original order, filtered by final cell. -/
def sourceRows (owner : Fin N → Fin C) (c : ℕ) : List (Fin N) :=
  (List.finRange N).filter fun i => decide ((owner i).val = c)

/-- Typed bundle rows in the same order as the physical stable section. -/
def groups (owner : Fin N → Fin C) (header : Fin N → BundleHeader) (c : ℕ) : List BundleHeader :=
  (sourceRows owner c).map header

/-- The start ordinal for cell `c`, measured in bundles. -/
def «prefix» (g : ℕ → List BundleHeader) : ℕ → ℕ
  | 0 => 0
  | c+1 => «prefix» g c + (g c).length

@[simp] theorem prefix_zero (g : ℕ → List BundleHeader) : «prefix» g 0 = 0 := rfl

theorem prefix_succ (g : ℕ → List BundleHeader) (c : ℕ) :
    «prefix» g (c+1) = «prefix» g c + (g c).length := rfl

theorem prefix_mono (g : ℕ → List BundleHeader) : Monotone («prefix» g) :=
  monotone_nat_of_le_succ fun c => Nat.le_add_right («prefix» g c) _

@[simp] theorem mem_sourceRows {owner : Fin N → Fin C} {c : ℕ} {j : Fin N} :
    j ∈ sourceRows owner c ↔ (owner j).val = c := by simp [sourceRows]

theorem groups_of_ge (owner : Fin N → Fin C) (header : Fin N → BundleHeader)
    {c : ℕ} (hc : C ≤ c) : groups owner header c = [] := by
  have empty : sourceRows owner c = [] := List.eq_nil_iff_forall_not_mem.mpr fun i hi =>
    ((mem_sourceRows.mp hi) ▸ (owner i).isLt).not_ge hc
  simp [groups,empty]

/-- Flattening the stable groups covers every source ordinal exactly once. -/
theorem grouped_perm (owner : Fin N → Fin C) :
    ((List.range C).flatMap (sourceRows owner)).Perm (List.finRange N) := by
  have nd : ((List.range C).flatMap (sourceRows owner)).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun c _ => (List.nodup_finRange N).filter _, List.nodup_range.imp ?_⟩
    intro c d hne
    exact List.disjoint_left.mpr fun j hc hd => hne ((mem_sourceRows.mp hc).symm.trans (mem_sourceRows.mp hd))
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange N)).mpr
  intro j
  simp only [List.mem_finRange, iff_true, List.mem_flatMap, List.mem_range, mem_sourceRows]
  exact ⟨(owner j).val,(owner j).isLt,rfl⟩

private theorem prefix_length (g : ℕ → List BundleHeader) (c : ℕ) :
    «prefix» g c = ((List.range c).flatMap g).length := by
  induction c with
  | zero => rfl
  | succ c ih => simp [prefix_succ, List.range_succ, ih]

/-- The past ordinal of the last group is the original number of bundles. -/
theorem prefix_groups (owner : Fin N → Fin C) (header : Fin N → BundleHeader) :
    «prefix» (groups owner header) C = N := by
  rw [prefix_length]
  change ((List.range C).flatMap fun c => (sourceRows owner c).map header).length = N
  rw [← List.map_flatMap, List.length_map, (grouped_perm owner).length_eq, List.length_finRange]

/-- Local row lookup in a cell and its inverse on source ordinals. -/
def sourceEquiv (owner : Fin N → Fin C) :
    (Σ c : Fin C, Fin (sourceRows owner c.val).length) ≃ Fin N :=
  (Equiv.sigmaCongrRight fun c =>
    ((List.nodup_finRange N).filter _).getEquiv (sourceRows owner c.val) |>.trans
      (Equiv.subtypeEquivRight fun _ => mem_sourceRows.trans Fin.ext_iff.symm)).trans
    (Equiv.sigmaFiberEquiv owner)

/-- Looking up a local ordinal in the compacted directory reads its original header. -/
theorem groups_get (owner : Fin N → Fin C) (header : Fin N → BundleHeader) (c : Fin C)
    (i : Fin (sourceRows owner c.val).length) :
    (groups owner header c.val)[i.val]'(by simp [groups]) =
      header (sourceEquiv owner ⟨c,i⟩) := List.getElem_map header

/-- Within a cell, the local ordinals strictly preserve source order. -/
theorem source_order (owner : Fin N → Fin C) (c : Fin C) :
    StrictMono (fun i => sourceEquiv owner ⟨c,i⟩) := by
  change StrictMono (sourceRows owner c.val).get
  have h : (List.finRange N).SortedLT := by
    apply StrictMono.sortedLT
    intro i j hij
    simpa using hij
  exact (List.sortedLT_iff_pairwise.mpr (h.pairwise.filter _)).strictMono_get

/-- The six-word scalar payload used by the sort is the serialization of the typed group. -/
theorem selected_fields (owner : Fin N → Fin C) (header : Fin N → BundleHeader) (c : Fin C) :
    BundleSort.selected owner header c = (groups owner header c.val).flatMap BundleHeader.words := by
  simp only [BundleSort.selected, groups, sourceRows, List.flatMap_map, Fin.ext_iff]

/-- Six scalar words per compacted bundle, including when the section is empty. -/
theorem fields_length (rows : List BundleHeader) :
    (rows.flatMap BundleHeader.words).length = 6 * rows.length := by
  induction rows with
  | nil => rfl
  | cons r rows ih => simp [BundleHeader.words, Nat.mul_succ, ih]

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBundleSortPhysical

/-! # Reading whole bottom-bundle headers from the geometry evaluator's return

The two marker ranks come from the RAM written by the physical geometry program.
Each cell's section contains exactly the six fields of its assigned source rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open CellPacketGeometry PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryFrameEncoding GeometryAdvice RoutingISA.CellPacket
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0241 (geometry_word)

variable {σ : Type*} [Fintype σ] {C N b k w u : ℕ}

/-- The true output section bounds and words, read from physical returned memory. -/
structure SectionSpec (fit : C+6*N+C ≤ 2^b) (owner : Fin N → Fin C) (header : Fin N → BundleHeader)
    (mem : ℕ → ℕ) (dest : ℕ) : Prop where
  /-- All inverse rank words are legal addresses inside the returned payload bank. -/
  rankBound : ∀ i : Fin (2^b), mem (dest+(2^b+i.val)) < 2^b
  /-- The two rank words are strictly ordered even when the cell owns no bundles. -/
  markerOrder : ∀ c, mem (dest+(2^b+(Markers.start fit c).val)) < mem (dest+(2^b+(Markers.stop fit c).val))
  /-- Both bounds and all stored words agree with the stable cell subsequence. -/
  cell : ∀ c, let range := sectionRange mem dest (Markers.start fit c) (Markers.stop fit c)
    range.2 = (selected owner header c).length ∧ WordsAt mem range.1 (selected owner header c)

/-- Gate count of the full shared frame, including both forward sorting and restoring
marker addresses to source order. -/
theorem geometry_size_le (C b : ℕ) (up : Frame σ (Pins N k w)) :
    (geometry (source C b up)).size ≤ up.size + 2^b*(k+w) + 1 +
      (1 + 2^b * (((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + (w+b) + b^2*(24*(w+b)+1))) :=
  (geometry_size _).le.trans (Nat.add_le_add (source_size C b up) (sortedFrame_size b k w))

/-- Read the same complete sections when the stable sort is one output block of a
larger joint geometry run. The hypothesis concerns only the physical scalar outputs. -/
theorem SectionSpec.of_words (up : Frame σ (Pins N k w)) (x : σ → Bool)
    (owner : Fin N → Fin C) (header : Fin N → BundleHeader)
    (rect : C+6*N+C ≤ 2^b) (keysFit : C < 2^k) (positionsFit : 2^b ≤ 2^w)
    (keys : ∀ i, value (fun j => up.eval x (.inl (i,.inl j))) = (owner i).val)
    (payload : ∀ i f, value (fun j => up.eval x (.inl (i,.inr (f,j)))) = scalar (header i) f)
    (mem : ℕ → ℕ) (dest : ℕ)
    (result : ∀ i : Fin (2^b+2^b), mem (dest+i.val) =
      value (fun j => (geometry (source C b up)).eval x (.inl (i,j)))) :
    SectionSpec rect owner header mem dest := by
  let raw := fun i => (source C b up).eval x (.inl i)
  obtain ⟨pk,pv,_⟩ := source_values (b := b) up x owner header keysFit keys payload
  obtain ⟨π,rank,values,positions⟩ := sortedFrame_values raw positionsFit
  have read (p : CellPacketGeometry.Bank b) : mem (dest+(finSumFinEquiv p).val) =
      value (fun j => (sortedFrame b k w).eval raw (p,j)) := by
    rw [result]
    simp only [geometry_word,raw]
  have loc (i : Fin (2^b)) : mem (dest+(2^b+i.val)) = (π.symm i).val :=
    (read (.inr i)).trans (positions i)
  have markerOrder (c : Fin C) : mem (dest+(2^b+(Markers.start rect c).val)) <
      mem (dest+(2^b+(Markers.stop rect c).val)) := by
    rw [loc,loc]
    apply Markers.start_lt_stop rect (fun z => owner (coord z).1) c π
    change Stable.key raw = _ at pk
    simpa only [pk] using rank
  refine ⟨fun i => (loc i).trans_lt (π.symm i).isLt,markerOrder,fun c => ?_⟩
  have same : Stable.key raw (Markers.start rect c) = Stable.key raw (Markers.stop rect c) := by
    change Stable.key raw = _ at pk
    rw [pk]; simp [Markers.key]
  obtain ⟨size,stored⟩ := range_read (Stable.key raw) (Stable.weight raw) mem dest π rank
    (fun i => (read (.inl i)).trans (values i)) loc (Markers.start rect c) (Markers.stop rect c) same
  let range := sectionRange mem dest (Markers.start rect c) (Markers.stop rect c)
  change range.2 = (inside (Stable.key raw) _ _).length at size
  change WordsAt mem range.1 ((inside (Stable.key raw) _ _).map (Stable.weight raw)) at stored
  change Stable.key raw = _ at pk
  change Stable.weight raw = _ at pv
  rw [pk,pv,inside_words rect owner header] at stored
  rw [pk] at size
  have len := congrArg List.length (inside_words rect owner header c)
  simp only [List.length_map] at len
  exact ⟨size.trans len,stored⟩

set_option maxRecDepth 4000 in
/-- The common geometry evaluator writes all stable bottom-bundle header sections and
their true marker addresses, with the usual unique accepted path and tick bound. -/
theorem execute_sections (up : Frame σ (Pins N k w)) (owner : Fin N → Fin C) (header : Fin N → BundleHeader)
    (rect : C+6*N+C ≤ 2^b) (keysFit : C < 2^k)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : RoutingISA.Bank w) (m : Memory w) (f : BroadcastFrame)
    (a : Stripe) (L : RoutingISA.Pins.Layout) (P : RoutingISA.Pins.ProcessorFields L) (l : GeometryOutput.Layout)
    (base start : ℕ) (src : Fin u → ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val) (positionsFit : 2^b ≤ 2^w) :
    let t := compile (geometry (source C b up)) pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub m f a L P l base start src t x →
    up.eval input (.inr ()) = true →
    (∀ i, value (fun j => up.eval input (.inl (i,.inl j))) = (owner i).val) →
    (∀ i f, value (fun j => up.eval input (.inl (i,.inr (f,j)))) = scalar (header i) f) →
    ∃ es z mz, Runs pub mac reconstruct s m es z mz ∧
      traceCost es ≤ GeometryAdviceRate.ticks t.size u (2^b+2^b) w w ∧
      SectionSpec rect owner header (readings mz) l.dest ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  intro t input layout physical accepted keys values
  have hv := (source_values (b := b) up input owner header keysFit keys values).2.2
  let g := geometry (source C b up)
  have accept : g.eval input (.inr ()) = true := (geometry_valid ..).trans (hv.trans accepted)
  obtain ⟨es,z,mz,run,ticks,output,unique⟩ :=
    (frame_execute pub mac s m f a L P l base start src g pins x fit space layout physical).2 accept
  refine ⟨es,z,mz,run,ticks,SectionSpec.of_words up input owner header rect keysFit positionsFit keys values
    (readings mz) l.dest (fun i => ?_),unique⟩
  rw [readings,output]
  exact Nat.mod_eq_of_lt (value_lt _)

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionChosenArenaRate

/-! # A uniform physical startup allocation for the selected stretch reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP VPVNP.BurstRAM Filter
open TeamContraction.ProcessorSlots

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {G : PaidIdentity K dim labels} {aux : ι → K} {q : ℕ}
variable {pc reg routines m g : ℕ} {Q Γ : Type} [Fintype Q]

set_option maxRecDepth 3500 in
/-- For each charged chart family one length threshold works for every later chart,
selected program, actual exterior routing and team. The chosen packet fits on the
literal advice slots, and the complete startup arena leaves a full batch of n-word
processor regions free below the physical word ceiling. -/
theorem StretchSchedule.eventually_chosenArena (sched : StretchSchedule) (f : ℕ → ℕ)
    (poly : PolynomiallyBounded f) (A C : ℕ) {α ξ : ℝ} (hx : 0 < ξ) (hxa : ξ ≤ α)
    (P : TeamOpcode.Program pc reg 32 routines) (lib : Fin routines → TeamSite.Macro Q Γ m g) :
    ∀ᶠ n : ℕ in atTop, let r := stretch sched.ρ n
      let T := f (adviceScale sched.σ sched.ρ n)
      let teams := sched.teamsPred n
      let W := sched.word n
      let link := TeamScales.link ξ (teams+1) n
      let free := siteFree P lib α r W n
      ∀ {k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
        {R : CommonField G aux q k s ord} (chart : AdvisedBranch R) [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
        (reader : ChosenReader chart (teams+1) r (sched.multBits n) (sched.tally n) W (T+6)),
        reader.charge ≤ A*(T+1)^C →
        ∀ (L : Routing.WireLayout (teams+1) r link) (e : ℕ), 0 < L.header →
        SiteGeometry P lib α ξ r n teams W e → TeamScales.logWidth r n ≤ W →
        let arena := reader.startupArena (n := n) P lib free link L.header
        reader.packetBitCount ≤ r ∧ arena.next < r*n ∧ arena.next+r*n < 2^W := by
  filter_upwards [sched.eventually_nativePackets (G := G) (aux := aux) (q := q) f poly A C 1,
    StartupArena.eventually_fits hx hxa] with n packets space
  intro r T teams W link free k s ord R chart _ _ reader charge L e hdr geometry wide arena
  let loc : ReaderPlacement W := ⟨0,0,0,0,0,0,0,0,fun _ => 0⟩
  have cost := packets chart reader charge 0 0 0 0 0 loc.extension
  change 1*((reader.packetAt loc).bits.length+_+_+1+_) < r at cost
  rw [one_mul,reader.packetAt_length] at cost
  have copied : reader.packetBitCount ≤ r := by omega
  have three := L.three
  let edge : Routing.Block (teams+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have header : L.header ≤ r*link := by have := L.fits edge; omega
  have procs : 0 < r := Nat.pos_of_mul_pos_right (hdr.trans_le header)
  have peers : 0 < link := Nat.pos_of_mul_pos_left (hdr.trans_le header)
  have positive : 0 < TeamScales.block ξ n := by
    have row := geometry.localInput
    have used := Nat.mul_pos (by omega : 0 < teams) peers
    change 2*TeamScales.literal α n + teams*link ≤ 3*TeamScales.block ξ n at row
    omega
  have bounds := space r (teams+1) L.header reader.packetBitCount W procs three header
    (copied.trans (Nat.le_mul_of_pos_right r positive)) wide
  have size : arena.literal = TeamScales.literal α n := geometry.literalSize
  have eq : arena = (⟨teams+1,r,TeamScales.literal α n,link,L.header,reader.packetBitCount⟩ : StartupArena) := by
    change (⟨teams+1,r,arena.literal,link,L.header,reader.packetBitCount⟩ : StartupArena) = _
    rw [size]
  exact ⟨copied,eq.symm ▸ bounds⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end
