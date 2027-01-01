module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0269
public import OAI.Computability.BorderVNP.PlaneProof.S0081
public import OAI.Computability.BorderVNP.PlaneProof.S0089
public import OAI.Computability.BorderVNP.PlaneProof.S0257
public import OAI.Computability.BorderVNP.PlaneProof.S0205
public import OAI.Computability.BorderVNP.PlaneProof.S0100
public import OAI.Computability.BorderVNP.PlaneProof.S0084
public import OAI.Computability.BorderVNP.PlaneProof.S0152
public import OAI.Computability.BorderVNP.PlaneProof.S0270
public import OAI.Computability.BorderVNP.PlaneProof.S0249
public import OAI.Computability.BorderVNP.PlaneProof.S0258

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryCounts

/-! # Computing the two dynamic list counts and the live sparse geometry words

Each site has a fixed number of boxes and a fixed sparse row schema. Two batched
histograms sum these lengths by the actual cell labels. Every word of the live
source table is then a constant, an existing geometry result, or one of those
two list counts. No dynamic cell table is installed as advice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ E : Type*} [Fintype σ] [Fintype E] {s C k w N M : ℕ}

/-- A tag is either a moving original site or a hardwired cell. -/
abbrev Owner (s C : ℕ) := Fin s ⊕ Fin C

/-- The numeric sources in the sparse public tape. -/
inductive Atom (E : Type*) (C : ℕ)
  | field (field : E)
  | literal (n : ℕ)
  | boxes (c : Fin C)
  | rows (c : Fin C)

/-- Original site-location pins, upstream evaluated scalar words, and validation. -/
abbrev Input (s k w : ℕ) (E : Type*) := (Fin s × Fin k) ⊕ ((E × Fin w) ⊕ Unit)

private noncomputable def scalar {T : Type*} (w n : ℕ) : Fin w → Expr T := PackedHistogram.fixed (Fin.ofNat (2^w) n)

private theorem scalar_value {T : Type*} (x : T → Bool) (w n : ℕ) (h : n < 2^w) :
    wordValue x (scalar w n) = n := by simp [scalar,PackedHistogram.fixed_value,Nat.mod_eq_of_lt h]

/-- Number of designated entries in all sites owned by this cell. -/
def total (owner : Fin s → Fin C) (n : Fin s → ℕ) (c : Fin C) :=
  ∑ j, if owner j = c then n j else 0

private noncomputable def counts (s C k w : ℕ) (E : Type*) [Fintype E] (n : Fin s → ℕ) :
    Frame (Input s k w E) (Fin C × Fin w) :=
  PackedHistogram.queries (layout (Fin s) (Fin C)) (fun j i => .input (.inl (j,i)))
    (fun j => scalar w (n j)) (fun c => scalar k c.val)

private theorem counts_value (n : Fin s → ℕ) (x : Input s k w E → Bool) (owner : Fin s → Fin C)
    (keys : ∀ j, value (fun i => x (.inl (j,i))) = (owner j).val)
    (small : C < 2^k) (fits : ∀ c, total owner n c < 2^w) (c : Fin C) :
    value (fun i => (counts s C k w E n).eval x (c,i)) = total owner n c := by
  have entry (j : Fin s) : n j < 2^w := by
    have h := Finset.single_le_sum (f := fun a : Fin s => if owner a = owner j then n a else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact (by simpa only [total,ite_true] using h : n j ≤ total owner n (owner j)).trans_lt (fits _)
  let K := fun (j : Fin s) i => (StatementCircuit.Expr.input (.inl (j,i)) : Expr (Input s k w E))
  have hk (j) : wordValue x (K j) = (owner j).val := keys j
  have all (a : ℕ) : (∑ j : Fin s, if wordValue x (K j) = a then wordValue x (scalar w (n j)) else 0) < 2^w := by
    simp only [hk,scalar_value x w _ (entry _)]
    by_cases h : a < C
    · have eqn (j : Fin s) : (owner j).val = a ↔ owner j = ⟨a,h⟩ := ⟨fun he => Fin.ext he,fun he => congrArg Fin.val he⟩
      simpa only [eqn,total] using fits ⟨a,h⟩
    · have no (j : Fin s) : (owner j).val ≠ a := by have := (owner j).isLt; omega
      simp [no]
  have read := queries_value (layout (Fin s) (Fin C)) K (fun j => scalar w (n j)) (fun c => scalar k c.val) x all c
  simpa only [counts,K,hk,scalar_value x w _ (entry _),scalar_value x k c.val (c.isLt.trans small),
    Fin.val_inj,total] using read

private abbrev Stage (s C k w : ℕ) (E : Type*) :=
  Input s k w E ⊕ ((Fin C × Fin w) ⊕ (Fin C × Fin w))

private noncomputable def ownerBit (z : Owner s C) (j : Fin k) : Expr (Stage s C k w E) :=
  z.elim (fun v => .input (.inl (.inl (v,j)))) (fun c => scalar k c.val j)

private noncomputable def atomBit (z : Atom E C) (j : Fin w) : Expr (Stage s C k w E) :=
  match z with
  | .field e => .input (.inl (.inr (.inl (e,j))))
  | .literal n => scalar w n j
  | .boxes c => .input (.inr (.inl (c,j)))
  | .rows c => .input (.inr (.inr (c,j)))

private noncomputable def prepare (boxes rows : Fin s → ℕ) (C k w : ℕ) (E : Type*) [Fintype E] :=
  (Crossing.parallelFrame (counts _ C k w E boxes) (counts _ C k w E rows)).withInput

private noncomputable def emit (data : Fin N → Owner s C × Atom E C) (chunk : Fin M → Owner s C) :
    Schema.Pins N M k w E → Expr (Stage s C k w E)
  | .inl (i,.inl j) => ownerBit (data i).1 j
  | .inl (i,.inr j) => atomBit (data i).2 j
  | .inr (.inl (i,j)) => ownerBit (chunk i) j
  | .inr (.inr x) => .input (.inl (.inr x))

/-- Form all public natural words and all chunk cell keys from the true geometry
labels, upstream scalar operands, and the two counts computed by batched sort. -/
noncomputable def frame (up : Frame σ (Input s k w E)) (boxes rows : Fin s → ℕ)
    (data : Fin N → Owner s C × Atom E C) (chunk : Fin M → Owner s C) : Frame σ (Schema.Pins N M k w E) :=
  ((prepare boxes rows C k w E).step (emit data chunk)).subst up

/-- Numerical value of one of the four word sources. -/
def Atom.eval (owner : Fin s → Fin C) (boxes rows : Fin s → ℕ) (field : E → ℕ) : Atom E C → ℕ
  | .field e => field e
  | .literal n => n
  | .boxes c => total owner boxes c
  | .rows c => total owner rows c

/-- Each retained word and the source/descriptor owners are values of the actual
shared frames, with only word-capacity and physical location hypotheses. -/
theorem frame_values (up : Frame σ (Input s k w E)) (boxes rows : Fin s → ℕ)
    (data : Fin N → Owner s C × Atom E C) (chunk : Fin M → Owner s C) (x : σ → Bool)
    (owner : Fin s → Fin C) (keys : ∀ i, value (fun j => up.eval x (.inl (i,j))) = (owner i).val)
    (small : C < 2^k) (bf : ∀ c, total owner boxes c < 2^w) (rf : ∀ c, total owner rows c < 2^w)
    (literals : ∀ i n, (data i).2 = .literal n → n < 2^w) :
    let f := frame up boxes rows data chunk
    let args := fun e => value fun j => up.eval x (.inr (.inl (e,j)))
    (∀ i, value (fun j => f.eval x (.inl (i,.inl j))) = ((data i).1.elim owner id).val) ∧
    (∀ i, value (fun j => f.eval x (.inl (i,.inr j))) = (data i).2.eval owner boxes rows args) ∧
    (∀ i, value (fun j => f.eval x (.inr (.inl (i,j)))) = ((chunk i).elim owner id).val) ∧
    ∀ y, f.eval x (.inr (.inr y)) = up.eval x (.inr y) := by
  intro f args
  let z := (prepare boxes rows C k w E).eval (up.eval x)
  have own (a : Owner s C) : wordValue z (ownerBit a) = (a.elim owner id).val := by
    cases a with
    | inl i => simpa [ownerBit,wordValue,z,prepare,StatementCircuit.Expr.eval] using keys i
    | inr c => exact scalar_value z k c.val (c.isLt.trans small)
  have vals (i) : wordValue z (atomBit (data i).2) = (data i).2.eval owner boxes rows args := by
    cases h : (data i).2 with
    | literal n => exact scalar_value z w n (literals i n h)
    | field e => simp [atomBit,wordValue,z,prepare,StatementCircuit.Expr.eval,Atom.eval,args]
    | boxes c => simpa [atomBit,wordValue,z,prepare,StatementCircuit.Expr.eval,Atom.eval] using
        counts_value boxes (up.eval x) owner keys small bf c
    | rows c => simpa [atomBit,wordValue,z,prepare,StatementCircuit.Expr.eval,Atom.eval] using
        counts_value rows (up.eval x) owner keys small rf c
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_,fun y => ?_⟩
  · exact (by simpa only [f,frame,Frame.subst_eval,Frame.step_eval,emit,wordValue,z] using own (data i).1)
  · exact (by simpa only [f,frame,Frame.subst_eval,Frame.step_eval,emit,wordValue,z] using vals i)
  · exact (by simpa only [f,frame,Frame.subst_eval,Frame.step_eval,emit,wordValue,z] using own (chunk i))
  · simp [f,frame,emit,prepare,StatementCircuit.Expr.eval]

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryArrays

/-! # Canonical public and descriptor subsequences of a physical sort return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort Packing.Word RoutingISA.CellPacket

variable {C N p d k w M : ℕ} {E S Orig : Type}

private theorem get_filter {α β : Type*} (xs : List α) (keep : α → Bool) (v : α → β) :
    (((List.finRange xs.length).filter (fun i => keep xs[i.val])).map (fun i => v xs[i.val])) =
      (xs.filter keep).map v := by
  have h := congrArg (fun ys : List α => (ys.filter keep).map v) (List.map_get_finRange xs)
  simpa only [List.filter_map,List.map_map,Function.comp_def,List.get_eq_getElem] using h

private theorem select_eq (rows : List (Fin C × ℕ)) (c : Fin C) :
    (rows.filter (fun r => decide (r.1=c))).map Prod.snd = SiteWords.select c rows := by
  induction rows with
  | nil => rfl
  | cons r rows ih => by_cases h : r.1=c <;> simp [SiteWords.select,h] at ih ⊢ <;> exact ih

/-- The sorted word section of the typed public shape is precisely the public
portion of the private macro packet for this cell. -/
theorem publicArray (D : SiteWords.Directory S Orig C) (fit : C+D.words.length+C ≤ 2^p) (c : Fin C) :
    let owner := fun i : Fin D.words.length => D.words[i.val].1
    let payload := fun i : Fin D.words.length => D.words[i.val].2
    (inside (fun i => Markers.key owner (Markers.row C D.words.length i.val))
      (Markers.start fit c) (Markers.stop fit c)).map
      (fun i => Markers.word payload (Markers.row C D.words.length i.val)) =
    (CellSparse.Packet.Source.plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).flatMap
      CellSparse.Packet.Source.Part.publicBuffer := by
  intro owner payload
  rw [Markers.inside_words]
  exact (get_filter D.words _ Prod.snd).trans ((select_eq D.words c).trans (D.select_words c))

/-- The weighted source-array prefix computed from raw ordinals is exactly the
rank used by a typed span in the public shape. -/
theorem select_prefix (xs : List (Fin C × ℕ)) (c : Fin C) (i : Fin xs.length) :
    (((List.finRange xs.length).take i.val).filter (fun j => decide (xs[j.val].1=c))).length =
      (SiteWords.select c (xs.take i.val)).length := by
  rw [← select_eq,List.length_map]
  have eqn := congrArg (fun ys : List (Fin C × ℕ) => ((ys.take i.val).filter (fun r => decide (r.1=c))).length)
    (List.map_get_finRange xs)
  simpa only [← List.map_take,List.filter_map,List.length_map,Function.comp_def,List.get_eq_getElem] using eqn

/-- First and last public ordinals of the typed block certify the arithmetic
descriptor against the actual stable sort. -/
theorem Links.of_span {raw : List (Fin C × ℕ)} {c : Fin C} {prior : ℕ} {xs : List ℕ}
    (sp : SiteWords.Span raw c prior xs.length) (nonempty : 0 < xs.length)
    {arg : E → ℕ} {slot : Orig → ℕ} {parts : List (CellSparse.Packet.Source.Part Orig)}
    {refs : List (Reference raw.length E)}
    (rest : Links (fun i => raw[i.val].1) c arg slot (prior+xs.length) parts refs) :
    Links (fun i => raw[i.val].1) c arg slot prior (.publicWords xs :: parts)
      (.words sp.first.ordinal sp.last.ordinal :: refs) :=
  .words _ _ nonempty sp.first.owner sp.last.owner
    ((select_prefix raw c sp.first.ordinal).trans sp.first.rank)
    ((select_prefix raw c sp.last.ordinal).trans sp.last.rank) rest

private theorem coord_values (own : Fin M → Fin C) (ref : Fin M → Reference N E)
    (fit : C+N+C ≤ 2^p) (dest H : ℕ) (oper : E ⊕ Fin (2^p) → ℕ) (c : Fin C) :
    ((Schema.coords M).filter (fun r => decide (own r.1 = c))).map
      (fun r => ((ref r.1).fields fit dest H r.2).eval oper) =
    ((List.finRange M).filter (fun i => decide (own i = c))).flatMap
      (fun i => (ref i).values fit dest H oper) := by
  unfold Schema.coords
  generalize List.finRange M = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => by_cases eqn : own a = c <;>
      simp [eqn,Reference.values,List.ofFn_succ,ih]


/-- Stable selection in the descriptor bank yields the three evaluated fields of every
selected chunk, including all explicitly reserved blank rows. -/
theorem descriptorSection (fit : C+N+C ≤ 2^p)
    (space : C+(Schema.coords M).length+C ≤ 2^d) (dest H : ℕ)
    (own : Fin M → Fin C) (ref : Fin M → Reference N E) (c : Fin C) (op : E ⊕ Fin (2^p) → ℕ) :
    let down := fun q : Fin (Schema.coords M).length => own ((Schema.coords M)[q.val]).1
    let key := fun i : Fin (2^d) => Markers.key down (Markers.row C (Schema.coords M).length i.val)
    let value := fun i : Fin (2^d) => (Schema.expression C d fit dest H ref i).eval op
    (inside key (Markers.start space c) (Markers.stop space c)).map value =
      (((List.finRange M).filter fun i => decide (own i=c)).map ref).flatMap (Reference.values fit dest H op) := by
  intro down key value
  let data := fun q : Fin (Schema.coords M).length =>
    let z := (Schema.coords M)[q.val]
    ((ref z.1).fields fit dest H z.2).eval op
  have hv (i) : value i = Markers.word data (Markers.row C (Schema.coords M).length i.val) := by
    dsimp only [value,Schema.expression]
    cases Markers.row C (Schema.coords M).length i.val <;> rfl
  rw [funext hv]
  rw [show key = fun i : Fin (2^d) => Markers.key down (Markers.row C (Schema.coords M).length i.val) from rfl,
    Markers.inside_words]
  have lists := get_filter (Schema.coords M) (fun z => decide (own z.1=c))
    (fun z => ((ref z.1).fields fit dest H z.2).eval op)
  rw [lists,coord_values]
  rw [List.flatMap_map]

/-- The descriptor section has no unused triples. It is the native table for
the correctly linked original and public parts, in their canonical order. -/
theorem descriptorArray {Site : Type} (fit : C+N+C ≤ 2^p)
    (space : C+(Schema.coords M).length+C ≤ 2^d) (dest H : ℕ)
    (own : Fin M → Fin C) (owner : Fin N → Fin C) (ref : Fin M → Reference N E)
    (arg : E → ℕ) (slot : Site → ℕ) (fs : Site → List CellSparse.Factor)
    (c : Fin C) (parts : List (CellSparse.Packet.Source.Part Site))
    (linked : Links owner c arg slot 0 parts (((List.finRange M).filter fun i => decide (own i=c)).map ref))
    (π : Equiv.Perm (Fin (2^p)))
    (rank : Monotone fun i => 2*Markers.key owner (Markers.row C N (π i).val)*2^p+(π i).val) :
    let down := fun q : Fin (Schema.coords M).length => own ((Schema.coords M)[q.val]).1
    let key := fun i : Fin (2^d) => Markers.key down (Markers.row C (Schema.coords M).length i.val)
    let value := fun i : Fin (2^d) => (Schema.expression C d fit dest H ref i).eval (Sum.elim arg (fun j => (π.symm j).val))
    (inside key (Markers.start space c) (Markers.stop space c)).map value =
      descriptors (CellSparse.Packet.Source.chunks slot H fs (dest+(π.symm (Markers.start fit c)).val+1) parts) := by
  exact (descriptorSection fit space dest H own ref c _).trans (by
    simpa only [Nat.add_zero] using linked.descriptors fit dest H fs π rank)

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedReportWriter

/-! # Native writer for a bottom box's report bindings

The delivered sidecar lists three words for each weighted source. The third
word is its relative report lane. The writer binds that lane for all copies
to a consecutive interval of use guesses and pins the unused lanes to zero.
Its only stores go to the supplied output cursor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.Writer

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM CellSparse

/-- Consecutive scalar stores, advancing the packet cursor in register 28. -/
def push : List Reg → Code
  | [] => .nop
  | r :: rs => .seq (.store 28 r) (.seq (.binary .add 28 28 42) (push rs))

/-- The count and the loop's small constants. -/
def setup : Code := .block [.constant 40 0, .load 41 20, .constant 42 1,
  .constant 43 0, .constant 44 3]

/-- Read the third word of the current sidecar position and rebase its report lane. -/
def readLane : Code := .block [.binary .add 45 40 42, .binary .mul 45 45 44,
  .binary .add 45 20 45, .load 46 45, .binary .add 46 25 46]

/-- A tagged equality record, with both three-word ports in packet order. -/
def equalRegs : List Reg := [42,21,42,46,26,42,24,42,42]

/-- Advance to the next source and its block of use guesses. -/
def advance : Code := .block [.binary .add 24 24 21, .binary .add 29 29 42,
  .binary .add 40 40 42]

/-- Emit one equality for the entire bundle of copies. -/
def body : Code := .block [readLane, push equalRegs, advance]

/-- Rebase the unused suffix and measure its length. -/
def tailLane : Code := .block [.binary .sub 47 27 41, .binary .add 46 19 41,
  .binary .add 46 25 46]

/-- A tagged zero record with its three-word port. -/
def zeroRegs : List Reg := [43,21,47,46,26,42]

/-- Emit a single zero record. A zero-length suffix has a valid empty check. -/
def finish : Code := .block [tailLane,push zeroRegs,.binary .add 29 29 42]

/-- Fixed native report writer. The input pointer and all other caller registers
below 40 except the three output cursors are preserved. -/
def program : Code := .block [setup,.whileLt 40 41 body,finish]

/-- Chronological effect of consecutive scalar stores. -/
def write (m : ℕ → ℕ) (a : ℕ) : List ℕ → ℕ → ℕ
  | [] => m
  | x :: xs => write (Function.update m a x) (a+1) xs

/-- Concatenation of packet fragments is chronological composition of their stores. -/
theorem write_append (m : ℕ → ℕ) (a : ℕ) (xs ys : List ℕ) :
    write m a (xs++ys) = write (write m a xs) (a+xs.length) ys := by
  induction xs generalizing m a with
  | nil => simp [write]
  | cons x xs ih => simp only [List.cons_append,List.length_cons,write,ih]; congr 1; omega

/-- Words before and after the emitted packet survive every store. -/
theorem write_outside (m : ℕ → ℕ) (a : ℕ) (xs : List ℕ) (j : ℕ)
    (outside : j < a ∨ a+xs.length ≤ j) : write m a xs j = m j := by
  induction xs generalizing a m with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at outside
    rw [write, ih _ _ (by omega), Function.update_of_ne (by omega : j ≠ a)]

/-- Each output word equals the corresponding scalar in the packet. -/
theorem write_read (m : ℕ → ℕ) (a : ℕ) (xs : List ℕ) (i : Fin xs.length) :
    write m a xs (a+i) = xs[i] := by
  induction xs generalizing m a with
  | nil => exact i.elim0
  | cons x xs ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.val_zero,Nat.add_zero,write]
      rw [write_outside _ _ _ _ (Or.inl (by omega)),Function.update_self]
      rfl
    · simpa [write,Nat.add_assoc,Nat.add_comm 1] using ih (Function.update m a x) (a+1) k

private theorem push_eval (pub : Arg → ℕ) (z : NatState) (rs : List Reg)
    (unit : z.reg 42 = 1) (fresh : 28 ∉ rs) :
    (push rs).fixedEval pub z =
      ⟨Function.update z.reg 28 (z.reg 28 + rs.length), write z.mem (z.reg 28) (rs.map z.reg)⟩ := by
  induction rs generalizing z with
  | nil => simp [push,Code.fixedEval,Code.evalNat,write,Function.update_eq_self]
  | cons r rs ih =>
    let u : NatState := ⟨Function.update z.reg 28 (z.reg 28+1),
      Function.update z.mem (z.reg 28) (z.reg r)⟩
    have htail : 28 ∉ rs := fun h => fresh (.tail _ h)
    have hu : u.reg 42 = 1 := by simpa [u] using unit
    have hmap : rs.map u.reg = rs.map z.reg := by
      apply List.map_congr_left
      intro v hv
      have hne : v ≠ (28 : Reg) := by rintro rfl; exact htail hv
      exact Function.update_of_ne hne ..
    have head : (push (r::rs)).fixedEval pub z = (push rs).fixedEval pub u := by
      simp [push,Code.fixedEval,Code.evalNat,addressOp,unit,u]
    rw [head,ih u hu htail,hmap]
    simp [u,write,Function.update_idem,Nat.add_assoc,Nat.add_comm 1]

private theorem push_safe (pub : Arg → ℕ) (w : ℕ) (z : NatState) (rs : List Reg)
    (unit : z.reg 42 = 1) (fit : z.reg 28 + rs.length < 2^w) :
    (push rs).fixedSafe w pub z := by
  induction rs generalizing z with
  | nil => trivial
  | cons r rs ih =>
    let u : NatState := ⟨Function.update z.reg 28 (z.reg 28+1),
      Function.update z.mem (z.reg 28) (z.reg r)⟩
    have hu : u.reg 42 = 1 := by simpa [u] using unit
    have hf : u.reg 28 + rs.length < 2^w := by simpa [u,Nat.add_assoc,Nat.add_comm 1] using fit
    have tail := ih u hu hf
    simp only [push,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,
      unit,true_and]
    exact ⟨by simp only [List.length_cons] at fit; omega,tail⟩

/-- Input register values, before reading the sidecar's count. -/
structure Frame where
  /-- First staging lane in a one-copy box. -/
  orig : ℕ
  /-- Base of the decoded sidecar words. -/
  side : ℕ
  /-- Number of copies in the bottom bundle. -/
  copies : ℕ
  /-- First externally guessed use lane. -/
  useStart : ℕ
  /-- Base of the box inside the assignment bank. -/
  base : ℕ
  /-- Physical copy stride, including the reserved suffix. -/
  stride : ℕ
  /-- Reserved staging lanes per copy. -/
  cap : ℕ
  /-- First free output word. -/
  dst : ℕ
  /-- Number of records previously emitted. -/
  previousRows : ℕ

/-- The static ABI inputs held through all loop iterations. -/
def Frame.static (f : Frame) (z : NatState) : Prop :=
  z.reg 19 = f.orig ∧ z.reg 20 = f.side ∧ z.reg 21 = f.copies ∧
  z.reg 25 = f.base ∧ z.reg 26 = f.stride ∧ z.reg 27 = f.cap

/-- The frozen register interface at the start of the fragment. -/
def Frame.loaded (f : Frame) (z : NatState) : Prop :=
  f.static z ∧ z.reg 24 = f.useStart ∧ z.reg 28 = f.dst ∧ z.reg 29 = f.previousRows

/-- Sidecar input and supplemental output are disjoint, and all reached indices fit. -/
structure Frame.Fits (f : Frame) (w n : ℕ) (rel : ℕ → ℕ) : Prop where
  /-- Enough staging lanes for this site's weighted sources. -/
  count_le : n ≤ f.cap
  /-- The last sidecar word can be addressed. -/
  side_end : f.side+3*n < 2^w
  /-- The one-past-end output cursor can be represented. -/
  dst_end : f.dst+9*n+6 < 2^w
  /-- The record count after emitting all bindings and the padding record fits. -/
  count_end : f.previousRows+n+1 < 2^w
  /-- The compact use cursor after the last copy fits. -/
  use_end : f.useStart+n*f.copies < 2^w
  /-- The unused suffix starts at an address representable even when it is empty. -/
  padding_base : f.base+(f.orig+n) < 2^w
  /-- Every listed relative lane translates to a bank address. -/
  row_base : ∀ i < n, f.base+rel i < 2^w
  /-- Writing output cannot overwrite an unread sidecar word. -/
  disjoint : f.side+3*n < f.dst ∨ f.dst+9*n+6 ≤ f.side

/-- Equality tying a staged lane to the external guesses for all copies. -/
def Frame.equalRow (f : Frame) (i rel : ℕ) : Record :=
  .equal f.copies 1 (stagedPort f.base f.stride rel) (usePort (f.useStart+i*f.copies))

/-- Exactly one row pins the whole unused suffix. -/
def Frame.zeroRow (f : Frame) (n : ℕ) : Record :=
  .zero f.copies (f.cap-n) (stagedPort f.base f.stride (f.orig+n))

/-- Prefix of rows already emitted by the source scan. -/
def Frame.rows (f : Frame) (rel : ℕ → ℕ) : ℕ → List Record
  | 0 => []
  | i+1 => f.rows rel i ++ [f.equalRow i (rel i)]

/-- The prefix occupies exactly nine words per source regardless of the bundle multiplicity. -/
theorem Frame.rows_words_length (f : Frame) (rel : ℕ → ℕ) (n : ℕ) :
    ((f.rows rel n).flatMap Packet.record).length = 9*n := by
  induction n with
  | zero => simp [rows]
  | succ n ih => simp [rows,ih,equalRow,Packet.record,Packet.port,Nat.mul_succ]

/-- The fragment never touches the other caller registers in any successful run. -/
theorem program_keeps {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (run : Runs pub mac program s m es t mt)
    (r : Reg) (hr : r.val < 40) (h24 : r ≠ 24) (h28 : r ≠ 28) (h29 : r ≠ 29) : t r = s r := by
  have h : ∀ i : Reg, i.val < 40 → i ≠ 24 → i ≠ 28 → i ≠ 29 → program.keeps i = true := by decide
  exact run.keepsReg (h r hr h24 h28 h29)

end Packing.BottomReports.Writer

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellTeamExteriorCharge

/-! # The total exterior-bank width of the cells on one native team

Only crossing cables and attached ports enter the canonical supplied bank.
A crossing cable contributes its width to each owned endpoint. Each directed
label bin has its actual rounded slot capacity. Port fields form a subset of
the scheduled deliveries, so their true widths use the same checked team limit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical Crossing Packing.CellAddresses
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0241 (twoEnds ends_le_raw)
open scoped Classical

private theorem fiber_eq {I : Type*} [Fintype I] (p : I → Prop) [DecidablePred p] (size : I → ℕ) :
    (∑ i : {i // p i}, size i.val) = ∑ i, if p i then size i else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun _ => by simp) _).symm

private theorem assigned_add {I : Type*} [Fintype I] (owner : I → ℕ) (team : ℕ) (x y : I → ℕ) :
    assignedSum owner team (fun i => x i+y i)=assignedSum owner team x + assignedSum owner team y := by
  unfold assignedSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

private theorem assigned_congr {I : Type*} [Fintype I] (owner : I → ℕ) (team : ℕ) (x y : I → ℕ)
    (eq : ∀ i, x i=y i) : assignedSum owner team x=assignedSum owner team y := by rw [funext eq]

/-- Split every owned cell's actual bank into its two endpoint roles and its supplied ports. -/
theorem supplied_eq {z : ℕ} {P : Type*} {C : Type} [Fintype P] [Fintype C] {bits : P → ℕ}
    (N : Network z P bits) (cell : N.Site → C) (owner : C → ℕ) (team : ℕ) :
    assignedSum owner team (fun c => suppliedSize N cell c) =
      assignedSum (owner ∘ crossSrc N cell) team (crossWidth N cell) +
      assignedSum (owner ∘ crossDst N cell) team (crossWidth N cell) +
      assignedSum (owner ∘ cell ∘ N.attach) team bits := by
  classical
  let src := crossSrc N cell
  let dst := crossDst N cell
  let w := crossWidth N cell
  let port := cell ∘ N.attach
  let S (c : C) := ∑ e : {e // src e=c}, w e.val
  let T (c : C) := ∑ e : {e // dst e=c}, w e.val
  let B (c : C) := ∑ p : {p // port p=c}, bits p.val
  have per (c : C) : suppliedSize N cell c = S c+T c+B c := by
    rw [suppliedSize,Fintype.sum_sum_type]
    apply congrArg (·+B c)
    change (∑ e : {e // src e=c ∨ dst e=c}, w e.val) = _+_
    dsimp only [S,T]
    rw [fiber_eq,fiber_eq,fiber_eq,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    have diff : src e ≠ dst e := e.property
    by_cases hs : src e=c <;> by_cases hd : dst e=c <;> simp_all
  rw [assigned_congr owner team _ _ per,assigned_add,assigned_add]
  exact congrArg₂ Nat.add (congrArg₂ Nat.add (assignedSum_fibers src owner team w) (assignedSum_fibers dst owner team w))
    (assignedSum_fibers port owner team bits)

private theorem incidence {n d m : ℕ} (S : ℕ) (axis : Fin (n+1))
    (pair : Fin m → Label (n+1) d × Label (n+1) d) (w : Fin m → ℕ) (owner : Fin d → ℕ) (team : ℕ)
    (cap : ∀ p, load pair w p ≤ S) :
    assignedSum (fun e => owner ((pair e).1 axis)) team w + assignedSum (fun e => owner ((pair e).2 axis)) team w ≤
      2 * ownedRaw owner team S axis := by
  classical
  let left (e : Fin m) := (pair e).1 axis
  let right (e : Fin m) := (pair e).2 axis
  change assignedSum (owner ∘ left) team w + assignedSum (owner ∘ right) team w ≤ _
  rw [← assignedSum_fibers left owner team w,← assignedSum_fibers right owner team w,← assigned_add,
    assignedSum,ownedRaw,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  by_cases yes : owner u=team
  · simp only [yes,ite_true,fiber_eq,← Finset.sum_add_distrib]
    apply le_trans _ (ends_le_raw axis u pair w S cap)
    apply Finset.sum_le_sum
    intro e _
    by_cases hl : (pair e).1 axis = u <;> by_cases hr : (pair e).2 axis = u <;>
      (simp [left,right,twoEnds,hl,hr]; try omega)
  · simp [yes]

variable {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
variable {n blocks b K h : ℕ} {D : LengthDeclaration n g.groups}
variable {A : Type*} [Fintype A] {label : Fin g.cells → Label (n+1) g.groups}
variable {recv : A → Fin g.cells} {incoming : A → ℕ}

/-- Canonical supplied words over all assigned cells fit the per-team exterior
bound, directly from the actual checked loads, packed bin capacities and real
port-delivery intervals. -/
theorem supplied_le {z m : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network z P bits) (cell : N.Site → Fin g.cells) (ord : N.CrossingEdge cell ≃ Fin m)
    (result : GroupWeights.ScheduleResult g teams orig mem)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (X : ℕ) (pass : TeamNative.unscale (mem (teams.totals+team.val)) ≤ (X:ℚ)/256)
    (capacity : ∀ pair, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) pair ≤ blocks*(h*b))
    (portDelivery : BitDelivery (cell ∘ N.attach) bits recv incoming) :
    let owner := fun u : Fin g.groups => mem (teams.owners+u.val)
    assignedSum (fun c => owner (label c D.1)) team.val (fun c => suppliedSize N cell c) ≤ 2*(1000000*X/256)+X := by
  intro owner
  let who (c : Fin g.cells) := owner (label c D.1)
  let pair := cablePair ord (crossSrc N cell) (crossDst N cell) label
  let w := crossWidth N cell
  have edge (ft : Fintype (N.CrossingEdge cell)) (endPoint : N.CrossingEdge cell → Fin g.cells) :
      @assignedSum (N.CrossingEdge cell) ft (who ∘ endPoint) team.val w = assignedSum (who ∘ endPoint ∘ ord.symm) team.val (w ∘ ord.symm) := by
    let : Fintype (N.CrossingEdge cell) := ft
    exact (ord.symm.sum_comp (fun e => if who (endPoint e)=team.val then w e else 0)).symm
  have inc := incidence (blocks*(h*b)) D.1 pair (w ∘ ord.symm) owner team.val capacity
  change assignedSum who team.val (fun c => suppliedSize N cell c) ≤ _
  rw [supplied_eq]
  rw [edge _ (crossSrc N cell),edge _ (crossDst N cell)]
  have ⟨del,raw⟩ := assigned_input_bounds result image team X pass
  exact Nat.add_le_add (inc.trans (Nat.mul_le_mul_left 2 raw))
    ((portDelivery.load_le who team.val).trans del)

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATypedBatchEntry

/-! # Loading the typed argument directory from the live evaluator frame

Slot 30 gives the word width. Slots 89 and 90 hold this team's task array and
its current row count. A zero count falls through without calling a cell writer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM

/-- Fetch the three physical frame operands before any task-array access. -/
def loadDirectory : Code := .block [
  readFrame 40 62 63 30, readFrame 41 62 63 89, readFrame 42 62 63 90]

/-- The native argument-preparation stage on the common evaluator ABI. -/
def entry : Code := .seq loadDirectory scan

/-- The ABI loader visits the actual shared frame and leaves every other word intact. -/
theorem loadDirectory_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (fits : (pub 0).val+90 < 2^w) :
    ∃ es t, Runs pub macros loadDirectory s m es t m ∧ traceCost es ≤ loadDirectory.slots ∧
      (t 40).val=(m ((pub 0).val+30)).val ∧ (t 41).val=(m ((pub 0).val+89)).val ∧
      (t 42).val=(m ((pub 0).val+90)).val := by
  have safe : loadDirectory.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [loadDirectory,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
      addressOp,addressOpFits,readings]
    omega
  obtain ⟨es,t,run,cost,h⟩ := loadDirectory.runReadOnly pub macros m s safe
  refine ⟨es,t,run,cost,?_⟩
  change readings t 40=_ ∧ readings t 41=_ ∧ readings t 42=_
  rw [h]
  simp (config := {decide := true}) [loadDirectory,Code.block,readFrame,Code.evalNat,addressOp,readings]

/-- On a populated, allocated task table, the real ABI entry writes every packed
argument and publishes its start and length to the associated owner row. -/
theorem entry_run {w table count : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (tasks : ℕ → Task) (frame : (pub 0).val+90 < 2^w)
    (width : (m ((pub 0).val+30)).val=w) (base : (m ((pub 0).val+89)).val=table)
    (len : (m ((pub 0).val+90)).val=count) (space : table+7*count ≤ 2^w)
    (layout : Allocated w table count tasks)
    (source : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m)
    (room : ∀ i < count, (tasks i).callRow+2 < 2^w ∧ (tasks i).cell.Room w) :
    ∃ es t, Runs pub macros entry s m es t (written m tasks count) ∧
      traceCost es ≤ loadDirectory.slots+setup.slots+(∑ j ∈ Finset.range count, rowCharge (fun k => (tasks k).cell.cost w) j)+1 ∧
      Ready table count count t := by
  obtain ⟨gs,u,r,h,hw,hb,hl⟩ := loadDirectory_run pub macros s m frame
  have rows := layout.live m source
  obtain ⟨fs,z,next,hn,hz⟩ := scan_run (pub := pub) (macros := macros) u m tasks (by omega)
    (hw.trans width) (hb.trans base) (hl.trans len) space (fun i hi =>
      ⟨(rows i hi).1,(room i hi).1,(rows i hi).2,(room i hi).2⟩)
  refine ⟨_,z,r.seq next,?_,hz⟩
  rw [show traceCost (gs++fs) = traceCost gs+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
  omega

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPrivateTranslateScale

/-! # Combining source-scale bounds for the private translator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

/-- The first packet field contains the entire private wire count in binary. -/
theorem privateBits_le_packet (D : Directory) (k : ℕ) : k.bits.length ≤ (bits D k).length := by
  obtain ⟨tail,ht⟩ : ∃ tail : List Bool, bits D k = true :: (RationalHitting.StackLanguage.codeWord k.bits ++ tail) :=
    ⟨_,rfl⟩
  rw [ht,List.length_cons,List.length_append,RationalHitting.StackLanguage.codeWord_length]
  omega

/-- A bound for the packed burst also bounds the separately extracted sparse packet. -/
theorem packet_le_input (D : Directory) (k : ℕ) (external : List Bool) :
    (bits D k).length ≤ (input D k external).length := by
  simp only [input,List.length_append,RationalHitting.StackLanguage.codeWord_length]
  omega

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0212 (scalar_records_le)

/-- A common load and numerical bit bound control both the public transport
packet and the internal typed directory on which the four private passes run. -/
theorem compiler_input_sizes (A B j : ℕ) : ∃ C : ℕ, ∀ (D : Directory) k M E U L,
    1 ≤ L → D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D k U →
    U.size+1 ≤ B*L^j →
    (bits D k).length ≤ C*(M+E+1)^2*L^j ∧
    (Typed.directory D).length ≤ C*(M+E+1)^2*L^j := by
  refine ⟨320*(8*A+4)*(B+3),fun D k M E U L hL hs hm hr hu => ?_⟩
  have hw := words_length_from_static D k hs hm
  have ht := typed_directory_length D k hr
  have hp := scalar_records_le (words D k) (L:=(max 3 U).size)
    (fun x hx => Nat.size_le_size (words_bounded D k hr x hx))
  have hwidth : (max 3 U).size ≤ U.size+2 := by
    by_cases h : 3 ≤ U
    · rw [max_eq_right h]; omega
    · rw [max_eq_left (by omega)]
      have h3 : (3:ℕ).size = 2 := by decide
      omega
  have h1 := Nat.one_le_pow j L hL
  have hfield : 2*(max 3 U).size+2 ≤ 2*(B+3)*L^j := by nlinarith
  have hwords : (words D k).length ≤ (8*A+4)*(M+E+1)^2 :=
    hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  let core := (8*A+4)*(B+3)*(M+E+1)^2*L^j
  constructor
  · calc
      (bits D k).length ≤ _ := hp
      _ ≤ ((8*A+4)*(M+E+1)^2)*(2*(B+3)*L^j) := Nat.mul_le_mul hwords hfield
      _ = 2*core := by dsimp [core]; ring
      _ ≤ 320*core := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by dsimp [core]; ring
  · calc
      (Typed.directory D).length ≤ _ := ht
      _ ≤ 300*((8*A+4)*(M+E+1)^2)*((B+3)*L^j) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hwords) (hu.trans (Nat.mul_le_mul_right _ (by omega)))
      _ = 300*core := by dsimp [core]; ring
      _ ≤ 320*core := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by dsimp [core]; ring

end CellSparse.Packet

namespace CellPrivate

open CellSparse

/-- With one common expanded-size bound `W` and a separate field bit length
`L`, the four actual sparse passes and a quadratic-size packet give the stated
full translator clock. The exponent of `W` is preserved. -/
theorem translateClock_of_degree (d : ℕ) (hd : 4 ≤ d) : ∃ C : ℕ, ∀ (D : Directory) k B W L j,
    1 ≤ W → 1 ≤ L →
    Packet.Emit.passMeters D ≤ B*W^d*L^j →
    (Packet.bits D k).length ≤ B*W^2*L^j →
    translateClock D k ≤ C*(B+1)^2*W^d*L^(j+j+2) := by
  obtain ⟨C,hC⟩ := translateClock_le_passes
  refine ⟨3*C,fun D k B W L j hW hL hpasses hpacket => ?_⟩
  let T := (B+1)^2*W^d*L^(j+j+2)
  have hB : B ≤ (B+1)^2 := by nlinarith
  have hp : Packet.Emit.passMeters D ≤ T := hpasses.trans (by
    dsimp [T]
    gcongr; omega)
  have hW2 : 1 ≤ W^2 := Nat.one_le_pow _ _ hW
  have hLj := Nat.one_le_pow j L hL
  have hl : (Packet.bits D k).length+1 ≤ (B+1)*W^2*L^j := by
    have := Nat.mul_le_mul hW2 hLj
    nlinarith
  have hlen : ((Packet.bits D k).length+1)^2 ≤ T := calc
    _ ≤ ((B+1)*W^2*L^j)^2 := Nat.pow_le_pow_left hl 2
    _ = (B+1)^2*W^4*L^(j+j) := by rw [pow_add]; ring
    _ ≤ T := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left ((B+1)^2)
        (Nat.pow_le_pow_right hW hd)) (Nat.pow_le_pow_right hL (show j+j ≤ j+j+2 by omega))
  have hpriv := Packet.privateBits_le_packet D k
  have hlin : (Packet.bits D k).length+1 ≤ ((Packet.bits D k).length+1)^2 := by nlinarith
  have hsum : Packet.Emit.passMeters D+((Packet.bits D k).length+1)^2+k.bits.length+1 ≤ 3*T := by omega
  calc
    translateClock D k ≤ _ := hC D k
    _ ≤ C*(3*T) := Nat.mul_le_mul_left C hsum
    _ = _ := by dsimp [T]; ring

/-- The exponent accepted by the complete private multitape clock. -/
theorem translateClock_of_passBounds : ∃ C : ℕ, ∀ (D : Directory) k B W L j,
    1 ≤ W → 1 ≤ L →
    Packet.Emit.passMeters D ≤ B*W^96*L^j →
    (Packet.bits D k).length ≤ B*W^2*L^j →
    translateClock D k ≤ C*(B+1)^2*W^96*L^(j+j+2) := translateClock_of_degree 96 (by decide)

end CellPrivate

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellLocalSweepWidth

/-! # Width of the real scalar fields passed to each compact box visit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

/-- Bounds on the actual binary fields of the three prepared sweep parameters. -/
def ParamsWidth (x : Params) (W : ℕ) : Prop :=
  x.1.size+1 ≤ W ∧ x.2.1.size+1 ≤ W ∧ x.2.2.size+1 ≤ W

/-- Joint maximum of the raw scalar values and the three prepared parameters. -/
def visitMax (U : ℕ) (x : Params) : ℕ := max U (max x.1 (max x.2.1 x.2.2))

/-- The independently prepared parameters and the raw field bound are covered by the joint maximum. -/
theorem visitMax_bounds (U : ℕ) (x : Params) : U ≤ visitMax U x ∧ ParamsBound x (visitMax U x) := by
  unfold visitMax ParamsBound
  omega

/-- Cubing the joint field maximum to cover every cumulative occurrence ordinal
still requires only linearly many binary digits. -/
theorem visitMax_cube_width {U W : ℕ} {x : Params} (hu : U.size+1 ≤ W) (hp : ParamsWidth x W) :
    ((visitMax U x+1)^3).size+1 ≤ 3*W+2 := by
  obtain ⟨h₁,h₂,h₃⟩ := hp
  have hmax : visitMax U x < 2^W := max_lt (Nat.size_le.mp (by omega)) (max_lt
    (Nat.size_le.mp (by omega)) (max_lt (Nat.size_le.mp (by omega)) (Nat.size_le.mp (by omega))))
  have hpow := Nat.size_le_size (Nat.pow_le_pow_left (show visitMax U x+1 ≤ 2^W by omega) 3)
  rw [← pow_mul,Nat.size_pow] at hpow
  omega

/-- The complete source and resolved sweep span only depend on the widths of the
prepared parameters and of the raw fields. -/
theorem sweepSpan_static_width (D : Directory) (p : ℕ) (params : Params) {A M U W : ℕ}
    (hs : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) (h : RawFields D p U)
    (hu : U.size+1 ≤ W) (hp : ParamsWidth params W) :
    sweepSpan (params,D)+1 ≤ (300*(8*A+4)+8*A+8)*(M+1)^2*W := by
  obtain ⟨h₁,h₂,h₃⟩ := hp
  have hP : (paramsCode params).length+1 ≤ 8*W := by
    simp only [paramsCode,ExactQuantumFactoring.BitStackProgram.prodCode,
      ExactQuantumFactoring.BitStackProgram.pairBits_length,Nat.size_eq_bits_len]
    omega
  have hb := (blockSpan_static_width D p hs hstore h).trans (Nat.mul_le_mul_left _ hu)
  have hw : W ≤ (M+1)^2*W := Nat.le_mul_of_pos_left _ (by positivity)
  change (paramsCode params).length+blockSpan D+1 ≤ _
  calc _ ≤ 8*W+(300*(8*A+4)+8*A)*(M+1)^2*W := by omega
       _ ≤ 8*((M+1)^2*W)+(300*(8*A+4)+8*A)*(M+1)^2*W := by gcongr
       _ = _ := by ring

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellLocalSweepRows

/-! # Charging a whole native sweep by its actual factor-printer invocations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram

set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

/-- The uniform native clock for the complete compact sweep requires only a bound on
its individual fixed site-printer calls. No field or copied occurrence is expanded by
the compiler's directory traversal. -/
theorem sweepPrinter_rows_meter (mode : Pass) :
    ∃ K : ℕ, ∀ (x : SweepInput) (P : ℕ),
      (∀ (i : Fin x.2.blocks.length) (k : Fin x.2.blocks[i].factors.length),
        (printer mode).meter (factorAt (visit x i x.2.blocks[i]) k) ≤ P) →
      (sweepPrinter mode).meter x ≤ K*(P+1)^4*(sweepSpan x+1)^31 := by
  obtain ⟨F,frag⟩ := fragment_meter mode
  obtain ⟨S,sweep⟩ := sweepPrinter_meter mode
  let V := F*5^9
  refine ⟨S*(V+1)^2,fun x P hp => ?_⟩
  let t := sweepSpan x+1
  let H := V*(P+1)^2
  have ht : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
  have child (i : Fin x.2.blocks.length) :
      (fragment mode).meter (visit x i x.2.blocks[i]) ≤ H*t^14 := by
    let b := x.2.blocks[i]
    have hb : b ∈ x.2.blocks := List.getElem_mem ..
    have hi := list_length_le_code Typed.factor b.factors
    have hw := code_le_of_mem blockCode hb
    have hn : b.factors.length+1 ≤ t := by
      dsimp only [t,sweepSpan,blockSpan]
      simp only [blockCode,prodCode,pairBits_length] at hw
      omega
    have ha := visit_arg_size x i b hb
    have hc := frag (visit x i b) P (hp i)
    change (fragment mode).meter (visit x i b) ≤
      F*(b.factors.length+1)*((blockArgCode (visit x i b)).length+1)^9*(P+1)^2 at hc
    calc (fragment mode).meter (visit x i b) ≤ _ := hc
      _ ≤ F*t*(5*t)^9*(P+1)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left F hn) (Nat.pow_le_pow_left ha 9))
      _ = H*t^10 := by dsimp only [H,V]; ring
      _ ≤ H*t^14 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (by decide))
  have hb := sweep x H child
  have hz : 1 ≤ (P+1)^2 := Nat.one_le_pow _ _ (by omega)
  have hbig : H+1 ≤ (V+1)*(P+1)^2 := by
    rw [Nat.add_mul,Nat.one_mul]
    dsimp only [H]
    omega
  have hm := Nat.mul_le_mul_right (t^31) (Nat.mul_le_mul_left S (Nat.pow_le_pow_left hbig 2))
  calc (sweepPrinter mode).meter x ≤ S*(H+1)^2*t^31 := hb
    _ ≤ S*((V+1)*(P+1)^2)^2*t^31 := hm
    _ = _ := by simp only [Nat.mul_pow,← pow_mul,Nat.mul_assoc,t]

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellReportRowSource

/-! # Physical fields for one original indexed gadget subtotal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram ExactQuantumFactoring.BitStackProgram.Procedure

/-- The stored bit vector of an actual subtotal and its ordinal already fit in
the complete typed directory. -/
theorem report_argument_length (D : Directory) (i : Fin D.reportedCounts.length) :
    (prodCode Typed.directory (prodCode Nat.bits Typed.naturals) (D,i.val,D.reportedCounts[i])).length+1 ≤
      6*((Typed.directory D).length+1) := by
  let reports := listCode Typed.naturals D.reportedCounts
  have hi : i.val.bits.length ≤ i.val := by rw [Nat.size_eq_bits_len,Nat.size_le]; exact Nat.lt_two_pow_self
  have hn := list_length_le_code Typed.naturals D.reportedCounts
  have hb := code_le_of_mem Typed.naturals (List.getElem_mem (l := D.reportedCounts) i.isLt)
  have hh : reports.length ≤ (Typed.directory D).length := by
    simp only [reports,Typed.directory,prodCode,pairBits_length]
    omega
  change (Typed.naturals D.reportedCounts[i]).length ≤ reports.length at hb
  change _ ≤ reports.length at hn
  have ht := i.isLt
  simp only [prodCode,pairBits_length]
  omega

/-- Specialize the complete row printer to the directory, binary index, and
named wire list supplied by the native indexed report traversal. -/
theorem reportRow_meter_components (D : Directory) (i : Fin D.reportedCounts.length) :
    reportRow.meter (D,i.val,D.reportedCounts[i]) ≤ 10^149*((Typed.directory D).length+
      scopedGlue+rowCharge D i D.reportedCounts[i]+1) := by
  let enc := prodCode Nat.bits Typed.naturals
  let x := (D,i.val,D.reportedCounts[i])
  let env := first Typed.directory enc
  let rest := second Typed.directory enc
  let hd := (identity Typed.directory).comp env
  let hi := (first Nat.bits Typed.naturals).comp rest
  let hs := (second Nat.bits Typed.naturals).comp rest
  have hx := report_argument_length D i
  have he := meter_first Typed.directory enc x
  have hr := meter_second Typed.directory enc x
  have hdir := meter_comp (identity Typed.directory) env x
  have hid := meter_identity Typed.directory D
  have hidx := meter_comp (first Nat.bits Typed.naturals) rest x
  have hlist := meter_comp (second Nat.bits Typed.naturals) rest x
  have hf := meter_first Nat.bits Typed.naturals x.2
  have hsnd := meter_second Nat.bits Typed.naturals x.2
  have hpair : (enc x.2).length ≤ (prodCode Typed.directory enc x).length := by
    rw [prodCode,pairBits_length]; omega
  change env.meter x ≤ _ at he
  change rest.meter x ≤ _ at hr
  change hd.meter x ≤ 6*(env.meter x+(identity Typed.directory).meter D) at hdir
  change hi.meter x ≤ 6*(rest.meter x+(first Nat.bits Typed.naturals).meter x.2) at hidx
  change hs.meter x ≤ 6*(rest.meter x+(second Nat.bits Typed.naturals).meter x.2) at hlist
  change (prodCode Typed.directory enc x).length+1 ≤ _ at hx
  change (first Nat.bits Typed.naturals).meter x.2 ≤ 10*((enc x.2).length+1) at hf
  change (second Nat.bits Typed.naturals).meter x.2 ≤ 300*((enc x.2).length+1) at hsnd
  apply (gadgetRow_meter_le hd hi hs x).trans
  change 10^140*(hd.meter x+hi.meter x+hs.meter x+(prodCode Typed.directory enc x).length+scopedGlue+
    rowCharge D i D.reportedCounts[i]+1) ≤ _
  omega

/-- A bound on raw fields gives a polynomial bound on every scalar entering
the local report printer and its factor sweep. -/
theorem report_params_bound (D : Directory) (i : Fin D.reportedCounts.length) {p U B j n : ℕ}
    (hraw : RawFields D p U) (hU : U ≤ B*(n+2)^j) :
    Local.ParamsBound (D.visitCount,(D.visitCount+1)*(D.visitCount+1),i.val)
      ((B+2)^6*(n+2)^(6*j)) ∧ U ≤ (B+2)^6*(n+2)^(6*j) := by
  let Z := (n+2)^j
  have hZ : 1 ≤ Z := Nat.one_le_pow _ _ (by omega)
  have hbase : U+2 ≤ (B+2)*Z := by rw [Nat.add_mul]; change U ≤ B*Z at hU; omega
  have htop : (U+2)^6 ≤ (B+2)^6*(n+2)^(6*j) := by
    simpa only [Nat.mul_pow,Z,← Nat.pow_mul,Nat.mul_comm j 6] using Nat.pow_le_pow_left hbase 6
  have hvc := resolved_prefix_le D hraw D.blocks.length
  simp only [List.take_length] at hvc
  change D.visitCount ≤ U^3 at hvc
  have hplus : D.visitCount+1 ≤ (U+2)^3 := by
    apply (Nat.add_le_add_right hvc 1).trans
    nlinarith only [Nat.zero_le (U^2),Nat.zero_le U]
  have haux := Nat.pow_le_pow_left hplus 2
  rw [← pow_mul] at haux
  have hval : U ≤ (U+2)^6 := (show U ≤ U+2 by omega).trans (Nat.le_self_pow (by decide) _)
  have hv : D.visitCount ≤ (U+2)^6 := (Nat.le_succ _).trans (hplus.trans
    (Nat.pow_le_pow_right (by omega) (by decide)))
  have hi : i.val ≤ U := i.isLt.le.trans hraw.lengths.2.2
  exact ⟨⟨hv.trans htop,(by simpa only [pow_two] using haux.trans htop),hi.trans (hval.trans htop)⟩,
    hval.trans htop⟩

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end
