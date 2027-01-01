module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0245
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0083
public import OAI.Computability.BorderVNP.PlaneProof.S0091
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0150
public import OAI.Computability.BorderVNP.PlaneProof.S0194
public import OAI.Computability.BorderVNP.PlaneProof.S0244
public import OAI.Computability.BorderVNP.PlaneProof.S0183
public import OAI.Computability.BorderVNP.PlaneProof.S0167
public import OAI.Computability.BorderVNP.PlaneProof.S0202

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPaddingStage

/-! # Loading the endpoint owner and the directed-bin padding interval

The lookup decodes the source or target digit of the ordered-pair index. The cache
then loads the width and three consecutive metadata words and uses the occupied
width as the first padding ordinal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM HostScatter

/-- Select the label of this end and look up the group owner for the native axis. -/
def ownerStep (side : Bool) : Code := .block [
  .binary (if side then .mod else .div) 33 13 7, .binary .div 33 33 6,
  .binary .mod 33 33 4, .binary .add 33 8 33, .load 33 33]

/-- Fill the native bit-checker registers with the unused suffix of one bin. -/
def cacheStep (side : Bool) : Code := .block [
  .binary .add 34 9 13, .load 17 34, .binary .mul 15 25 26, .binary .sub 15 15 17, .copy 16 13,
  .binary .mul 34 3 13, .binary .add 34 11 34, .load 18 34, .binary .add 34 34 1, .load 19 34,
  .binary .add 34 34 1, .load 20 34, .copy 21 (if side then 1 else 0), .copy 22 0]

/-- Actual owner lookup from the chosen axis digit, preserving the public cache, directory
index and all memory words. -/
theorem run_ownerStep {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) {key : ℕ} (hk : key < l.count) (side : Bool) (s : Bank w) (m : Memory w)
    (fit : l.Fits w (readings m)) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = key) :
    BoundedRun pub mac (ownerStep side) s m (ownerStep side).slots
      (fun z => l.Ready z ∧ z.reg 13 = key ∧ z.reg 33 = l.owner (readings m) key side ∧ z.mem = readings m) := by
  let z := NatState.ofWords s m
  change l.Ready z at ready
  change z.reg 13 = key at idx
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r11,r12,r24,r25,r26,r27,r28,r29⟩ := ready
  have ha := fit.owner key hk side
  have safe : (ownerStep side).fixedSafe w (readings pub) z := by
    cases side <;> simpa (config := {decide := true})
      [ownerStep,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
        addressOpFits,addressOp,idx,r4,r6,r7,r8,fit.groups,fit.labels,fit.place,Layout.ownerAt,Layout.label] using ha
  apply ((ownerStep side).runFixed pub mac s m safe).mono le_rfl
  rintro _ rfl
  change l.Ready ((ownerStep side).fixedEval (readings pub) z) ∧ _
  cases side <;> simp (config := {decide := true})
    [ownerStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,Layout.Ready,Layout.owner,Layout.ownerAt,
      Layout.label,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r11,r12,r24,r25,r26,r27,r28,r29,idx,z] <;> simp [NatState.ofWords]

set_option maxHeartbeats 1200000 in
/-- Actual register contents for the entire directed-bin suffix. Its width is the
bin capacity minus the occupied width read from the live width array. -/
theorem run_cacheStep {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) {key : ℕ} (hk : key < l.count) (side : Bool) (s : Bank w) (m : Memory w)
    (fit : l.Fits w (readings m)) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = key) :
    BoundedRun pub mac (cacheStep side) s m (cacheStep side).slots
      (fun z => l.Ready z ∧ z.reg 13 = key ∧ (l.fields (readings m) key side).Ready z ∧ z.mem = readings m) := by
  let z := NatState.ofWords s m
  change l.Ready z at ready
  change z.reg 13 = key at idx
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r11,r12,r24,r25,r26,r27,r28,r29⟩ := ready
  have triple := fit.tripleAddress key hk
  have used : z.mem (l.widths+key) ≤ l.blocks*l.bc := fit.used key hk
  have stride : l.blocks*l.bc < 2^w := fit.stride
  have safe : (cacheStep side).fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [cacheStep,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,idx,r1,r3,r9,r11,r25,r26,
      fit.widthAddress key hk,stride,used]
    omega
  apply ((cacheStep side).runFixed pub mac s m safe).mono le_rfl
  rintro _ rfl
  change l.Ready ((cacheStep side).fixedEval (readings pub) z) ∧ _
  cases side <;> simp (config := {decide := true})
    [cacheStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,Layout.Ready,Layout.fields,Layout.stride,
      BitFields.Ready,BitFields.read,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r11,r12,r24,r25,r26,r27,r28,r29,
      idx,z] <;> simp [NatState.ofWords]

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedVertexEmit

/-! # Validating and emitting one team-owned packet's vertex references

The callback reads the selected term from the packet bank, inserts the
group bit in every local vertex rank, writes three-word references, and
advances the output cursor by the exact number of words written.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.VertexIndex VPVNP.BurstRAM

/-- Copy the persistent group, coordinate, dimension and output cursor to
the scratch inputs of the half-cube writer. -/
def moveShape : Code := .block [.copy 39 3,.copy 40 4,.copy 48 5,.copy 47 7]

/-- Advance the directory cursor by three words for each vertex just written. -/
def advanceDirectory : Code := .block [
  .constant 50 3, .binary .mul 50 50 46, .binary .add 7 7 50]

/-- Prepare and write the half-cube once its selector has passed validation. -/
def emitDecoded : Code := .seq moveShape (.seq prepareShape (.seq pass advanceDirectory))

/-- Full native callback for an owned packet, beginning with its actual bit prefix. -/
def emitPacket : Code := .seq SelectorRead.reader emitDecoded

/-- Tick allowance including selector validation, shape, all three stores per
vertex, and the final cursor advance. -/
def emitPacketCost (n width : ℕ) : ℕ :=
  SelectorRead.init.slots+width*(SelectorRead.step.slots+1)+1+(requireLt 43 42).slots +
    (4+(shapeSetup.slots+n*(shapeBody.slots+1)+1+(15*2^n+5+3)))

variable {w n d blocks : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem advance_run (s : Bank w) (m : Memory w) {out count : ℕ}
    (cursor : readings s 7 = out) (len : readings s 46 = count) (small : 3 < 2^w)
    (fit : out+3*count < 2^w) :
    BoundedRun pub macros advanceDirectory s m 3 (fun z => z.reg 7 = out+3*count ∧ z.mem = readings m) := by
  have prod : 3*count < 2^w := by omega
  have safe : advanceDirectory.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [advanceDirectory,Code.block,Code.fixedSafe,Code.safeReadOnly,
      Code.fixedEval,Code.evalNat,addressOp,addressOpFits,NatState.ofWords,small,len,cursor,prod,fit]
  apply (advanceDirectory.runFixed pub macros s m safe).mono (by decide)
  intro z hz
  subst z
  simp (config := {decide := true}) [advanceDirectory,Code.block,Code.fixedEval,Code.evalNat,addressOp,
    NatState.ofWords,len,cursor]

private theorem decoded_run (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (s : Bank w) (m : Memory w) {bank out sel : ℕ}
    (upper : readings s 15 = (p.1.1 i).val.2.val) (ori : readings s 25 = p.1.2.toNat)
    (group : readings s 3 = (groupSymbol p i high).val) (coord : readings s 4 = i.val)
    (dim : readings s 5 = n) (base : readings s 24 = bank) (cursor : readings s 7 = out)
    (term : readings s 43 = sel) (fit : out+3*2^n < 2^w)
    (indices : 2^(n+1) ≤ 2^w) (small : 3 < 2^w) :
    BoundedRun pub macros emitDecoded s m
      (4+(shapeSetup.slots+n*(shapeBody.slots+1)+1+(15*2^n+5+3))) fun z =>
      z.reg 7 = out+3*2^n ∧
      z.mem = image out bank sel (2^i.val) (ownerBit i p.1.2 high).toNat (readings m) (2^n) := by
  have safe : moveShape.fixedSafe w (readings pub) (.ofWords s m) := by simp [moveShape,Code.block,Code.fixedSafe,Code.safeReadOnly]
  apply (moveShape.runFixed pub macros s m safe).seq
  intro u mu hu
  have hl (r : Reg) (hr : r.val < 39) : readings u r = readings s r := by
    exact (congrArg (fun z : NatState => z.reg r) hu).trans
      (moveShape.fixedEval_protected _ _ (by decide) _ hr)
  have data : readings u 39 = readings s 3 ∧ readings u 40 = readings s 4 ∧
      readings u 48 = readings s 5 ∧ readings u 47 = readings s 7 ∧
      readings u 43 = readings s 43 ∧ readings mu = readings m := by
    change (NatState.ofWords u mu).reg 39 = _ ∧ (NatState.ofWords u mu).reg 40 = _ ∧
      (NatState.ofWords u mu).reg 48 = _ ∧ (NatState.ofWords u mu).reg 47 = _ ∧
      (NatState.ofWords u mu).reg 43 = _ ∧ (NatState.ofWords u mu).mem = _
    rw [hu]
    simp (config := {decide := true}) [moveShape,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords]
  obtain ⟨g,c,e,o,tr,mem⟩ := data
  have cap : 2^n < 2^w := by omega
  have shape := prepareShape_run pub macros p i high u mu ((hl 15 (by decide)).trans upper)
    ((hl 25 (by decide)).trans ori) (g.trans group) (c.trans coord) (e.trans dim) cap (by omega)
  apply shape.seq
  rintro v mv ⟨scale,digit,count,hm,keep,output⟩
  have bank' : (v 24).val = bank := (keep 24 (by decide)).trans ((hl 24 (by decide)).trans base)
  have sel' : (v 43).val = sel := (keep 43 (by decide)).trans (tr.trans term)
  have out' : (v 47).val = out := output.trans (o.trans cursor)
  change readings mv = readings mu at hm
  have run := pass_run pub macros i (ownerBit i p.1.2 high) v mv scale digit count
    (by rw [out']; exact fit.le) indices small
  apply run.seq
  rintro t mt ⟨img,low⟩
  have pointer := (low 7 (by decide)).trans ((keep 7 (by decide)).trans ((hl 7 (by decide)).trans cursor))
  have length := (low 46 (by decide)).trans count
  apply (advance_run t mt pointer length small fit).mono le_rfl
  intro z hz
  rw [bank',sel',out',hm,mem] at img
  exact ⟨hz.1,hz.2.trans img⟩

/-- A genuine returning packet callback exists precisely for a valid selector
prefix. Its memory image records that exact selected term and every vertex
of the incident group, and its output cursor advances by `3 * 2^n`. -/
theorem emitPacket_run (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (s : Bank w) (m : Memory w) {bank out width count : ℕ}
    (upper : readings s 15 = (p.1.1 i).val.2.val) (ori : readings s 25 = p.1.2.toNat)
    (group : readings s 3 = (groupSymbol p i high).val) (coord : readings s 4 = i.val)
    (dim : readings s 5 = n) (base : readings s 24 = bank) (cursor : readings s 7 = out)
    (bits : readings s 41 = width) (choices : readings s 42 = count)
    (word : width ≤ w) (input : bank+width ≤ 2^w) (fit : out+3*2^n < 2^w)
    (indices : 2^(n+1) ≤ 2^w) (small : 3 < 2^w) :
    TestRun pub macros emitPacket s m (emitPacketCost n width)
      (SelectorRead.Valid (readings m) bank width count) fun z =>
        z.reg 7 = out+3*2^n ∧
        z.mem = image out bank (SelectorRead.decoded (readings m) bank width).val
          (2^i.val) (ownerBit i p.1.2 high).toNat (readings m) (2^n) ∧
        (∀ j : Reg, j.val < 24 → j ≠ 7 → z.reg j = readings s j) ∧
        z.reg 41 = width ∧ z.reg 42 = count := by
  let sel := (SelectorRead.decoded (readings m) bank width).val
  let Q (z : NatState) := z.reg 7 = out+3*2^n ∧ z.mem =
    image out bank sel (2^i.val) (ownerBit i p.1.2 high).toNat (readings m) (2^n)
  have r := SelectorRead.reader_run (pub := pub) (mac := macros) s m bank width count base bits choices
    (by omega) word input
  have tail u mu (h : (NatState.ofWords u mu).mem = readings m ∧ readings u 43 = sel ∧
      ∀ j, ¬ SelectorRead.Scratch j → readings u j = readings s j) :
      TestRun pub macros emitDecoded u mu
        (4+(shapeSetup.slots+n*(shapeBody.slots+1)+1+(15*2^n+5+3))) True Q := by
    obtain ⟨mem,rank,keep⟩ := h
    apply ((decoded_run p i high u mu ((keep 15 (by unfold SelectorRead.Scratch; decide)).trans upper)
      ((keep 25 (by unfold SelectorRead.Scratch; decide)).trans ori) ((keep 3 (by unfold SelectorRead.Scratch; decide)).trans group)
      ((keep 4 (by unfold SelectorRead.Scratch; decide)).trans coord) ((keep 5 (by unfold SelectorRead.Scratch; decide)).trans dim)
      ((keep 24 (by unfold SelectorRead.Scratch; decide)).trans base) ((keep 7 (by unfold SelectorRead.Scratch; decide)).trans cursor)
      rank fit indices small).mono le_rfl ?_).asTest (by decide)
    rintro z ⟨hz,himg⟩
    exact ⟨hz,himg.trans (congrArg (fun mm => image out bank sel (2^i.val)
      (ownerBit i p.1.2 high).toNat mm (2^n)) mem)⟩
  have checked := (r.seq tail).mono (Nat.le_refl _)
    (show SelectorRead.Valid (readings m) bank width count ∧ True ↔ SelectorRead.Valid (readings m) bank width count by simp)
    (fun _ (hq : Q _) => hq)
  have preserved : ∀ j : Reg, (j.val < 24 ∧ j ≠ 7 ∨ j = 41 ∨ j = 42) →
      emitPacket.keeps j = true := by decide
  have post {es t mt} (run : Runs pub macros emitPacket s m es t mt) (hq : Q (.ofWords t mt)) :=
    And.intro hq.1 (And.intro hq.2 (And.intro (fun j hj hne =>
      congrArg Fin.val (run.keepsReg (preserved j (.inl ⟨hj,hne⟩)))) (And.intro
      ((congrArg Fin.val (run.keepsReg (preserved 41 (.inr (.inl rfl))))).trans bits)
      ((congrArg Fin.val (run.keepsReg (preserved 42 (.inr (.inr rfl))))).trans choices))))
  constructor
  · intro valid
    obtain ⟨es,t,mt,run,cap,hq⟩ := checked.complete valid
    exact ⟨es,t,mt,run,cap,post run hq⟩
  · intro es t mt run
    obtain ⟨valid,hq⟩ := checked.sound run
    exact ⟨valid,post run hq⟩

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterStreams

/-! # The selector and crossing streams consumed by a physical packet

The per-packet crossing stream visits the directed edges in bank order and copies
exactly the selected prefix of every edge in the chosen direction. The length
is the packet's contribution to its broadcast row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

/-- A bit in the routed selector prefix, if this is a selector position. -/
def Position.selectorBit : Position → Option Bool
  | .selector b => some b | _ => none

/-- A bit in the routed crossing suffix, if this position lies on the chosen cut. -/
def Position.crossBit : Position → Option Bool
  | .crossing b => some b | _ => none

/-- Values of the two routed input streams in memory. -/
def BitsAt {w : ℕ} (m : Memory w) (addr : ℕ) (bs : List Bool) : Prop :=
  ∀ j : Fin bs.length, m (addr+j.val) = wordBit w bs[j]

/-- The head of a routed word is the bit at its incoming cursor. -/
theorem BitsAt.head {w : ℕ} {m : Memory w} {addr : ℕ} {b : Bool} {bs : List Bool}
    (h : BitsAt m addr (b::bs)) : m addr = wordBit w b := by simpa using h 0

/-- Reading one routed word exposes the remaining stream at the next address. -/
theorem BitsAt.tail {w : ℕ} {m : Memory w} {addr : ℕ} {b : Bool} {bs : List Bool}
    (h : BitsAt m addr (b::bs)) : BitsAt m (addr+1) bs := by
  intro j
  simpa [Nat.add_assoc,Nat.add_comm 1] using h j.succ

/-- The physical cursor counters after this scatter. -/
theorem advance_counts (ps : List Position) (c : Cursor) :
    advance ps c = ⟨c.selector+(ps.filterMap Position.selectorBit).length,
      c.crossing+(ps.filterMap Position.crossBit).length,c.dest+ps.length⟩ := by
  induction ps generalizing c with
  | nil => simp [advance]
  | cons p ps ih =>
    rw [advance,ih]
    cases p <;> simp [List.filterMap_cons,Cursor.next,Position.selectorBit,Position.crossBit,Nat.add_assoc,Nat.add_comm 1]

/-- The two actual routed lists in their disjoint source region supply the hypotheses of the native image theorem. -/
theorem prepared_of_streams {w : ℕ} (src : Set ℕ) (ps : List Position) (c : Cursor) (m : Memory w)
    (sels : BitsAt m c.selector (ps.filterMap Position.selectorBit))
    (cross : BitsAt m c.crossing (ps.filterMap Position.crossBit))
    (selIn : ∀ j < (ps.filterMap Position.selectorBit).length, c.selector+j ∈ src ∧ c.selector+j < 2^w)
    (crossIn : ∀ j < (ps.filterMap Position.crossBit).length, c.crossing+j ∈ src ∧ c.crossing+j < 2^w)
    (destOut : ∀ j < ps.length, c.dest+j ∉ src ∧ c.dest+j < 2^w) : Prepared src ps c m := by
  induction ps generalizing c with
  | nil => trivial
  | cons p ps ih =>
    have dest := destOut 0 (by simp)
    simp only [Nat.add_zero] at dest
    have dest' (j : ℕ) (hj : j < ps.length) := destOut (j+1) (by simpa using hj)
    cases p with
    | selector b =>
      simp only [List.filterMap_cons,Position.selectorBit,Position.crossBit,List.length_cons] at sels cross selIn crossIn
      have hdr := selIn 0 (by omega)
      refine ⟨⟨dest.1,dest.2,by simpa using hdr.1,by simpa using hdr.2,sels.head⟩,?_⟩
      exact ih (c.next (.selector b)) sels.tail cross
        (fun j hj => by simpa [Cursor.next,Nat.add_assoc,Nat.add_comm 1] using selIn (j+1) (by omega))
        crossIn (fun j hj => by simpa [Cursor.next,Nat.add_assoc,Nat.add_comm 1] using dest' j hj)
    | crossing b =>
      simp only [List.filterMap_cons,Position.selectorBit,Position.crossBit,List.length_cons] at sels cross selIn crossIn
      have hdr := crossIn 0 (by omega)
      refine ⟨⟨dest.1,dest.2,by simpa using hdr.1,by simpa using hdr.2,cross.head⟩,?_⟩
      exact ih (c.next (.crossing b)) sels cross.tail selIn
        (fun j hj => by simpa [Cursor.next,Nat.add_assoc,Nat.add_comm 1] using crossIn (j+1) (by omega))
        (fun j hj => by simpa [Cursor.next,Nat.add_assoc,Nat.add_comm 1] using dest' j hj)
    | localBit b | unused =>
      refine ⟨⟨dest.1,dest.2,trivial⟩,?_⟩
      exact ih _ sels cross selIn crossIn (fun j hj => by simpa [Cursor.next,Nat.add_assoc,Nat.add_comm 1] using dest' j hj)

variable {n b h K s : ℕ}

private theorem filterMap_length {α β : Type*} (xs : List α) (f : α → Option β) :
    (xs.filterMap f).length = (xs.map fun x => (f x).isSome.toNat).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : f x <;> simp [hx,ih, Nat.add_comm]

private theorem prefix_count {m k : ℕ} (hk : k ≤ m) :
    (∑ j : Fin m, (if j.val < k then 1 else 0 : ℕ)) = k := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then 1 else 0)]
  have cut : (Finset.range m).filter (· < k) = Finset.range k := by ext j; simp; omega
  rw [← Finset.sum_filter,cut]
  simp

/-- The number of copied crossing bits is independent of which of the two endpoint groups performs the scatter. -/
theorem body_cross_length (u : Selector n K h) (i : Fin (n+1)) (bit : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    ((bodyPositions u i bit x z).filterMap Position.crossBit).length =
      ∑ v : Vertex (n+1), payload (onEdge s) u.2 (v,i) := by
  classical
  rw [filterMap_length]
  simp only [bodyPositions,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  rw [← Equiv.sum_comp (bodyOrder n b h s)]
  simp only [Equiv.symm_apply_apply,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have hd (e : Ends n) (j : Fin (h*b)) :
      (Position.crossBit (ownedPosition u i bit x z (.inl (e,j)))).isSome.toNat = 0 := by
    simp only [ownedPosition]
    split_ifs <;> rfl
  have he (e : Edge (n+1)) (j : Fin (h*s)) :
      (Position.crossBit (ownedPosition u i bit x z (.inr (e,j)))).isSome.toNat =
        (if e.2 = i then (if j.val < payload (onEdge s) u.2 e then 1 else 0) else 0) := by
    simp only [ownedPosition]
    split_ifs <;> rfl
  simp only [hd,he,Finset.sum_const_zero,zero_add]
  simp [Finset.sum_ite_irrel,prefix_count (supplyWidth_le u _ s)]

/-- An owned physical packet consumes precisely its contribution to the verified declaration row. -/
theorem body_crossCount {d blocks : ℕ} (select : Packet n d blocks → Selector n K h)
    (p : Packet n d blocks) (i : Fin (n+1)) (bit : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool) :
    ((bodyPositions (select p) i bit x z).filterMap Position.crossBit).length =
      Physical.crossCount b s select (.inl p) i := body_cross_length ..

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISARowAccumSubtotals

/-! # The local mixed-radix tallies equal the physical declaration row

A strict row runs the packet counter and both singleton orientations.
A diagonal row has only one singleton orientation. The sums below are over
exactly the accepted positions of those counters and their physical bit slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RowAccum

open Physical Owned
open scoped Classical BigOperators

variable {n d blocks h K : ℕ}

private theorem fiberSum {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] (f : X → ℕ) :
    (∑ x : {x // P x}, f x.val) = ∑ x : X, if P x then f x else 0 := by
  exact (Finset.sum_subtype (Finset.univ.filter P) (fun _ => by simp) f).symm.trans (Finset.sum_filter ..)

private theorem rowSum {width : ℕ} (i j : Fin (n+1)) (r : Sym2 (Fin d))
    (f : Item n d blocks width → Fin (n+1) → ℕ) :
    (∑ p : {p : Packet n d blocks // itemRow i (.inl p : Item n d blocks width) = r}, f (.inl p.val) j) +
    (∑ z : {z : SingleSlot n d blocks width // itemRow i (.inr z : Item n d blocks width) = r},
      f (.inr z.val) j) = subtotals itemRow f i r j := by
  rw [fiberSum (fun p : Packet n d blocks => itemRow i (.inl p : Item n d blocks width) = r)
    (fun p => f (.inl p) j), fiberSum (fun z : SingleSlot n d blocks width =>
      itemRow i (.inr z : Item n d blocks width) = r) (fun z => f (.inr z) j),
    subtotals, Fintype.sum_sum_type]

/-- For unequal row symbols the packet slots and the two disjoint singleton scans
give the actual declared count at every candidate coordinate. -/
theorem strictRow_subtotal (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) (sym : Symbols d) :
    (∑ t : {t : Fin (packetTrials n d blocks) // packetTrialValid t},
        crossCount b s select (.inl (packetRowEquiv i sym t).val) j) +
    (∑ k : SingleScan blocks (h*b) i sym.val.1 sym.val.2 ⊕ SingleScan blocks (h*b) i sym.val.2 sym.val.1,
        crossCount b s select (.inr (singleStrictRowEquiv blocks (h*b) i _ _ sym.property.ne k).val) j) =
      subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) j := by
  let e := (packetRowEquiv (blocks := blocks) i sym).trans
    (Equiv.subtypeEquivRight fun p => (packet_itemRow_eq_iff (width := h*b) i sym p).symm)
  let g := singleStrictRowEquiv blocks (h*b) i sym.val.1 sym.val.2 sym.property.ne
  exact (congrArg₂ (· + ·)
    (Equiv.sum_comp e (fun p => crossCount b s select (.inl p.val) j))
    (Equiv.sum_comp g (fun z => crossCount b s select (.inr z.val) j))).trans (rowSum ..)

/-- For a diagonal row there are no packet contributions and one ordered singleton
scan gives the entire row. In particular the selected cut itself has zero width. -/
theorem diagonalRow_subtotal (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) (a : Fin d) :
    (∑ k : SingleScan blocks (h*b) i a a,
        crossCount b s select (.inr (singleDiagRowEquiv blocks (h*b) i a k).val) j) =
      subtotals itemRow (crossCount b s select) i (Sym2.mk a a) j := by
  let g := singleDiagRowEquiv blocks (h*b) i a
  rw [Equiv.sum_comp g (fun z => crossCount b s select (.inr z.val) j)]
  have empty (p : Packet n d blocks) : itemRow i (.inl p : Item n d blocks (h*b)) ≠ Sym2.mk a a :=
    fun eq => packet_row_not_diag i p (eq ▸ Sym2.mk_isDiag_iff.mpr rfl)
  rw [← rowSum i j (Sym2.mk a a) (crossCount b s select),
    fiberSum (fun p : Packet n d blocks => itemRow i (.inl p : Item n d blocks (h*b)) = Sym2.mk a a)
      (fun p => crossCount b s select (.inl p) j)]
  simp [empty]

end Cube.RowAccum

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAPacketTally

/-! # Native packet callback for the owned symbol-row scan

The stable register 8 points at eight metadata words. They specify the selector
bit width and number of terms, edge radix, row base, dimension, digit-scratch
base, slot count and edge width. The packet base in register 24 comes from the
owned candidate iterator. Only the row and the digit scratch can change in memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PacketTally

open RoutingISA VPVNP.BurstRAM Cube.Physical Cube.Tally
open scoped Classical

/-- The declared metadata agrees with the chosen physical cube instance. -/
structure Header (mem : ℕ → ℕ) (addr n K h row scratch s : ℕ) : Prop where
  /-- Bits per selector prefix. -/
  bits : mem (addr+0) = selectorWidth n K h
  /-- Number of valid mixed-radix selector ordinals. -/
  terms : mem (addr+1) = Fintype.card (Selector n K h)
  /-- Radix of the ordered edge tuple. -/
  radix : mem (addr+2) = Fintype.card (Edge (n+1))
  /-- Beginning of the current physical pair row. -/
  rowBase : mem (addr+3) = row
  /-- Number of candidate cut directions. -/
  dimension : mem (addr+4) = n+1
  /-- Temporary array for the decoded edge ordinals. -/
  digits : mem (addr+5) = scratch
  /-- Number of edge slots in the selector. -/
  count : mem (addr+6) = h
  /-- Width assigned to each selected edge. -/
  edgeWidth : mem (addr+7) = s

/-- Read an offset of the metadata relative to register 8. -/
def loadField (dst : Reg) (offset : Word 8) : RoutingISA.Code := .block [
  .constant 62 offset, .binary .add 62 8 62, .load dst 62]

/-- Install the selector reader and the accumulator's actual input registers. -/
def setup : RoutingISA.Code := .block [loadField 41 0,loadField 42 1,loadField 44 2,loadField 45 3,
  loadField 46 4,loadField 47 5,loadField 48 6,loadField 49 7]

/-- Read and validate a packet's genuine selector and add its edge contributions. -/
def callback : RoutingISA.Code := .seq setup (.seq SelectorRead.reader RowAccum.packetFromSelector)

/-- Slot and loop allowance for one accepted packet callback. -/
def cost (n K h : ℕ) := setup.slots + (SelectorRead.init.slots+
  selectorWidth n K h*(SelectorRead.step.slots+1)+1+(requireLt 43 42).slots + (15*h+7))

private theorem fieldSafe {w : ℕ} (dst : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ)
    (reg : Reg → ℕ) (addr : reg 8+f.val < 2^w) :
    (loadField dst f).safeReadOnly w p m reg := by
  simp (config := {decide := true}) [loadField,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,addr]
  omega

private theorem fieldValue (dst : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ) (reg : Reg → ℕ) :
    (loadField dst f).evalNat p m reg =
      Function.update (Function.update reg 62 (reg 8+f.val)) dst (m (reg 8+f.val)) := by
  simp (config := {decide := true}) [loadField,Code.block,Code.evalNat,addressOp]

private structure Inputs (r : Reg → ℕ) (n K h row scratch s : ℕ) : Prop where
  width : r 41 = selectorWidth n K h
  terms : r 42 = Fintype.card (Selector n K h)
  radix : r 44 = Fintype.card (Edge (n+1))
  rowBase : r 45 = row
  dimension : r 46 = n+1
  digits : r 47 = scratch
  count : r 48 = h
  edgeWidth : r 49 = s

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem setup_run (r : Bank w) (m : Memory w) (n K h row scratch s : ℕ)
    (head : Header (readings m) (readings r 8) n K h row scratch s)
    (addr : readings r 8+7 < 2^w) :
    BoundedRun pub mac setup r m setup.slots (fun z => z.mem = readings m ∧
      (∀ j : Reg, j.val < 41 → z.reg j = readings r j) ∧ Inputs z.reg n K h row scratch s) := by
  let reg := readings r
  let p := readings pub
  let mem := readings m
  have sa (dst : Reg) (f : Word 8) (hf : f.val ≤ 7) (z : Reg → ℕ) (keep : z 8 = reg 8) :
      (loadField dst f).safeReadOnly w p mem z := fieldSafe _ _ _ _ _ (by rw [keep]; change readings r 8+_ < _; omega)
  have safe : setup.safeReadOnly w p mem reg := by
    simp only [setup,Code.block,Code.safeReadOnly]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals apply sa _ _ (by decide); simp (config := {decide := true}) [fieldValue]
  obtain ⟨es,t,run,cap,eq⟩ := setup.runReadOnly pub mac m r safe
  refine ⟨es,t,m,run,cap,rfl,fun j hj => (congrFun eq j).trans (setup.evalNat_protected _ _ _ (by decide) j hj),?_⟩
  change Inputs (readings t) _ _ _ _ _ _
  rw [eq]
  obtain ⟨a,b,c,d,e,f,g,q⟩ := head
  simp only [Nat.add_zero] at a
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp (config := {decide := true}) [setup,Code.block,Code.evalNat,fieldValue,a,b,c,d,e,f,g,q]

/-- The unique decoded selector, with an empty result for malformed inputs. -/
noncomputable def selection (n K h : ℕ) (mem : ℕ → ℕ) (base : ℕ) : Option (Selector n K h) :=
  if good : SelectorRead.Valid mem base (selectorWidth n K h) (Fintype.card (Selector n K h))
    then some ((selectorOrder n K h).symm ⟨_,good.2⟩) else none

/-- A stored legal selector is precisely the one decoded by the callback. -/
theorem selection_of_stored {n K h : ℕ} {mem : ℕ → ℕ} {base : ℕ} {u : Selector n K h}
    (stored : SelectorRead.Stored mem base u) : selection n K h mem base = some u := by
  have valid : SelectorRead.Valid mem base (selectorWidth n K h) (Fintype.card (Selector n K h)) := by
    refine ⟨fun j hj => ?_,stored.rank ▸ (selectorOrder n K h u).isLt⟩
    rw [stored ⟨j,hj⟩]
    exact Nat.lt_succ_of_le (Bool.toNat_le _)
  simp only [selection,dite_eq_left valid,Option.some.injEq]
  apply (selectorOrder n K h).injective
  exact (Equiv.apply_symm_apply ..).trans (Fin.ext stored.rank)

/-- The actual contribution inferred from the packet bits. Its value on a rejected
prefix is zero, so a prefix sum can be defined on every input bank. -/
noncomputable def contribution {n d blocks : ℕ} (K h b s : ℕ) (mem : ℕ → ℕ) (base : ℕ)
    (p : Packet n d blocks) (j : Fin (n+1)) : ℕ :=
  match selection n K h mem base with
  | none => 0
  | some u => crossCount b s (fun _ => u) (.inl p) j

/-- State produced at the end of the concrete native packet callback. -/
def Added {n d blocks : ℕ} (K h b s : ℕ) (mem : ℕ → ℕ) (packet row scratch : ℕ)
    (p : Packet n d blocks) (z : NatState) : Prop :=
  (∀ j : Fin (n+1), z.mem (row+j.val) = mem (row+j.val) + contribution K h b s mem packet p j) ∧
  ∀ a, (a < row ∨ row+(n+1) ≤ a) → (a < scratch ∨ scratch+h ≤ a) → z.mem a = mem a

/-- Native execution accepts exactly the well-formed selector, adds its physical cut
widths, and preserves every word outside the two bounded work arrays. -/
theorem callback_test {n d blocks K h : ℕ} (r : Bank w) (m : Memory w) (p : Packet n d blocks)
    (b s row scratch packet : ℕ) (rp : readings r 24 = packet)
    (head : Header (readings m) (readings r 8) n K h row scratch s)
    (headerRoom : readings r 8+7 < 2^w) (packetRoom : packet+selectorWidth n K h ≤ 2^w)
    (rowRoom : row+(n+1) ≤ 2^w) (digitRoom : scratch+h ≤ 2^w)
    (separate : scratch+h ≤ row ∨ row+(n+1) ≤ scratch)
    (sumRoom : ∀ j < n+1, readings m (row+j)+h*s < 2^w) :
    TestRun pub mac callback r m (cost n K h)
      (SelectorRead.Valid (readings m) packet (selectorWidth n K h) (Fintype.card (Selector n K h)))
      (fun z => Added K h b s (readings m) packet row scratch p z ∧
        ∀ j : Reg, j.val < 41 → z.reg j = readings r j) := by
  let mem := readings m
  let ok := SelectorRead.Valid mem packet (selectorWidth n K h) (Fintype.card (Selector n K h))
  let P (z : NatState) := Added K h b s mem packet row scratch p z ∧
    ∀ j : Reg, j.val < 41 → z.reg j = readings r j
  have first := setup_run (pub := pub) (mac := mac) r m n K h row scratch s head headerRoom
  have second (t : Bank w) (mt : Memory w) (hz : readings mt = mem)
      (low : ∀ j : Reg, j.val < 41 → readings t j = readings r j)
      (input : Inputs (readings t) n K h row scratch s) := by
    have cap : selectorWidth n K h ≤ w := Nat.clog_le_of_le_pow (input.terms ▸ (t 42).isLt.le)
    exact SelectorRead.reader_run (pub := pub) (mac := mac) t mt packet _ _ ((low 24 (by decide)).trans rp)
      input.width input.terms (by omega) cap packetRoom
  have complete (good : ok) : BoundedRun pub mac callback r m (cost n K h) P := by
    obtain ⟨u,stored,_⟩ := (SelectorRead.valid_iff_existsUnique mem packet).mp good
    apply first.seq
    rintro t mt ⟨hm,low,input⟩
    have hm' : readings mt = mem := hm
    have read := (second t mt hm' low input).complete (hm' ▸ good)
    apply read.seq
    rintro v mv ⟨hmv,rank,keep⟩
    have keepReg (j : Reg) (h : ¬SelectorRead.Scratch j) : readings v j = readings t j := keep j h
    have back : readings mv = mem := hmv.trans hm'
    have rk : readings v 43 = (selectorOrder n K h u).val :=
      rank.trans (hm' ▸ stored.rank)
    have run := RowAccum.packetFromSelector_run pub mac v mv row scratch b s (fun _ => u) p
      rk ((keepReg 44 (by simp [SelectorRead.Scratch])).trans input.radix) ((keepReg 45 (by simp [SelectorRead.Scratch])).trans input.rowBase)
      ((keepReg 46 (by simp [SelectorRead.Scratch])).trans input.dimension) ((keepReg 47 (by simp [SelectorRead.Scratch])).trans input.digits)
      ((keepReg 48 (by simp [SelectorRead.Scratch])).trans input.count) ((keepReg 49 (by simp [SelectorRead.Scratch])).trans input.edgeWidth)
      rowRoom digitRoom separate (back ▸ sumRoom)
    obtain ⟨es,z,mz,rr,charge,post⟩ := run
    refine ⟨es,z,mz,rr,charge,⟨⟨fun j => ?_,fun a ha hd => (post.2.2 a ha hd).trans (congrFun back a)⟩,?_⟩⟩
    · simpa only [contribution,selection_of_stored stored,back] using post.1 j
    · intro j hj
      have stable : ∀ j : Reg, j.val < 41 → RowAccum.packetFromSelector.keeps j = true := by decide
      have untouched := stable j hj
      have outside : ¬SelectorRead.Scratch j := by
        rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num at hj
      exact (congrArg Fin.val (rr.keepsReg untouched)).trans ((keepReg j outside).trans (low j hj))
  refine ⟨complete,?_⟩
  intro es t mt rr
  obtain ⟨_,_,_,_,_,su,rest⟩ := Runs.seq_iff.mp rr
  obtain ⟨_,_,_,_,_,sr,_⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,hm,low,input⟩ := (first.asTest (by decide)).sound su
  have good := ((second _ _ hm low input).sound sr).1
  change SelectorRead.Valid (readings _) _ _ _ at good
  change readings _ = mem at hm
  rw [hm] at good
  have pass : ok := good
  exact ⟨pass,((complete pass).asTest (by decide)).sound rr |>.2⟩

end Cube.PacketTally

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPaddingTail

/-! # The native suffix checks test every physical padding pin

The runtime cursor enumerates all pairs of product labels. Its two owner lookups
recover the two endpoints' group owners. At each owner the resident kind, first
packet, and vertex fields give the same singleton or demand-bit address as the
physical host contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open HostAddress VPVNP.MotifBase Tally

variable {Team : Type*} {n d blocks b h K s : ℕ}

/-- Three actual directory words used at every product-label pair. -/
def TripleWords (n d blocks table : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ u v : Label (n+1) d,
    let a := table+3*(code u*d^(n+1)+code v)
    mem a = PairDirectory.kind d (code u) (code v) (n+1) ∧
      mem (a+1) = PairDirectory.firstPacketIndex d (code u) (code v) (n+1) blocks ∧
      mem (a+2) = PairDirectory.vertexNo d (code u) (code v) (n+1)

/-- Read the three fields directly from the verified image of the native directory pass. -/
theorem tripleWords_of_image {dir : PairDirectory.Layout} {orig mem : ℕ → ℕ}
    (image : PairDirectory.Image dir orig dir.count mem) (axes : dir.axes = n+1) :
    TripleWords n dir.d dir.blocks dir.table mem := by
  intro u v
  have z : dir.Z = dir.d^(n+1) := by simp [PairDirectory.Layout.Z,axes]
  have lt (x : Label (n+1) dir.d) : code x < dir.Z := z ▸ (finFunctionFinEquiv x).isLt
  simpa only [z,axes] using image.lookup (code u) (code v) (lt u) (lt v)

/-- Identification of a team's actual padding cache and memory tables with the
physical grouping, banks and occupied-width array. -/
structure TailHeader (i : Fin (n+1)) (group : Fin d → Team) (number : Team ↪ ℕ)
    (t : Team) (l : Layout) (mem used : ℕ → ℕ) (blocks b h K s : ℕ) : Prop where
  /-- Product alphabet size, radix, and selected coordinate place. -/
  alphabet : l.labels = d^(n+1) ∧ l.groups = d ∧ l.place = d^i.val
  /-- Native bin and packet bank shape. -/
  banks : l.blocks = blocks ∧ l.bc = h*b ∧ l.bankWidth = bankWidth n b h K s ∧
    l.selectorWidth = selectorWidth n K h
  /-- The physical site number stored in the public cache. -/
  site : l.team = number t
  /-- The owner table stores the physical team for every symbol of this coordinate. -/
  owners : ∀ g : Fin d, mem (l.owners+g.val) = number (group g)
  /-- The occupied-width words are those of the actual directed interval table. -/
  widths : ∀ key < l.count, mem (l.widths+key) = used key
  /-- Kind, first packet and vertex read from the actual native pair directory. -/
  triples : TripleWords n d blocks l.triples mem

private theorem key_lt (u v : Label (n+1) d) :
    code u*d^(n+1)+code v < d^(n+1)*d^(n+1) := by
  have hu := Nat.mul_le_mul_right (d^(n+1)) (finFunctionFinEquiv u).isLt
  rw [Nat.succ_mul] at hu
  exact (Nat.add_lt_add_left (finFunctionFinEquiv v).isLt _).trans_le hu

private theorem key_parts (u v : Label (n+1) d) :
    (code u*d^(n+1)+code v)/d^(n+1) = code u ∧ (code u*d^(n+1)+code v)%d^(n+1) = code v := by
  have hv : code v < d^(n+1) := (finFunctionFinEquiv v).isLt
  rw [Nat.mul_comm (code u),Nat.mul_add_div (Nat.zero_lt_of_lt hv),Nat.div_eq_of_lt hv,
    Nat.add_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hv]
  exact ⟨rfl,rfl⟩

private theorem key_surj {k : ℕ} (hk : k < d^(n+1)*d^(n+1)) :
    ∃ u v : Label (n+1) d, code u*d^(n+1)+code v = k := by
  have pos : 0 < d^(n+1) := by by_contra! h; have := Nat.eq_zero_of_le_zero h; simp [this] at hk
  let u : Fin (d^(n+1)) := ⟨k/d^(n+1),(Nat.div_lt_iff_lt_mul pos).2 hk⟩
  let v : Fin (d^(n+1)) := ⟨k%d^(n+1),Nat.mod_lt _ pos⟩
  refine ⟨finFunctionFinEquiv.symm u,finFunctionFinEquiv.symm v,?_⟩
  simp only [code,Equiv.apply_symm_apply,u,v]
  exact Nat.div_add_mod' ..

private theorem kind_cases (d u v axes : ℕ) :
    PairDirectory.kind d u v axes = 0 ∨ PairDirectory.kind d u v axes = 1 := by
  induction axes with
  | zero => exact Or.inr rfl
  | succ a ih => rw [PairDirectory.kind]; split <;> simp_all

variable {i : Fin (n+1)} {group : Fin d → Team} {number : Team ↪ ℕ}
  {t : Team} {l : Layout} {mem used : ℕ → ℕ}

/-- The integer digit read in register 33 belongs to the same owner as the native
endpoint of the original label pair. -/
theorem TailHeader.owner_eq (header : TailHeader i group number t l mem used blocks b h K s)
    (u v : Label (n+1) d) (side : Bool) :
    l.owner mem (code u*d^(n+1)+code v) side = number (endOwner i group side (u,v)) := by
  obtain ⟨hd,hg,hp⟩ := header.alphabet
  obtain ⟨hu,hv⟩ := key_parts u v
  cases side <;> simp only [Layout.owner,Layout.ownerAt,Layout.label,endOwner,Bool.false_eq_true,
    ↓reduceIte,hd,hg,hp,hu,hv]
  · exact (congrArg (fun k => mem (l.owners+k)) (code_digit u i)).trans (header.owners (u i))
  · exact (congrArg (fun k => mem (l.owners+k)) (code_digit v i)).trans (header.owners (v i))

/-- At the computed suffix index, the native cache reads the same bit address as the
singleton or antipodal packet of the physical host. -/
theorem TailHeader.source_eq (header : TailHeader i group number t l mem used blocks b h K s)
    (u v : Label (n+1) d) (side : Bool) (j : ℕ) :
    (l.fields mem (code u*d^(n+1)+code v) side).source j =
      address d (n+1) blocks (h*b) l.packets (bankWidth n b h K s) (selectorWidth n K h)
        l.singles (code u) (code v) (used (code u*d^(n+1)+code v)+j) side := by
  obtain ⟨hk,hf,hv⟩ := header.triples u v
  have lt := key_lt u v
  have hw := header.widths _ (show _ < l.count by simpa [Layout.count,header.alphabet.1] using lt)
  obtain ⟨hb,hbc,hbw,hs⟩ := header.banks
  rcases kind_cases d (code u) (code v) (n+1) with kind | kind <;>
    simp [Layout.fields,HostScatter.BitFields.source,address,hw,hk,hf,hv,hb,hbc,hbw,hs,kind]
  simp only [Nat.add_assoc]

/-- Across every actual team, passing the numeric directory scans is equivalent to
checking both owners of every unoccupied ordinal in the original product-label bins. -/
theorem valid_iff_tailTests {layout : Team → Layout} {memory : Team → ℕ → ℕ}
    (headers : ∀ t, TailHeader i group number t (layout t) (memory t) used blocks b h K s) :
    (∀ t, (layout t).Valid (memory t)) ↔ TailTests i group (fun t => (layout t).packets)
      (fun t => (layout t).singles) K s h b blocks memory used := by
  have width (t : Team) (k : ℕ) (hk : k < (layout t).count) (side : Bool) :
      ((layout t).fields (memory t) k side).width = blocks*(h*b)-used k := by
    simp [Layout.fields,Layout.stride,(headers t).banks.1,(headers t).banks.2.1,(headers t).widths k hk]
  constructor
  · intro tests t u v side own j hj
    let k := code u*d^(n+1)+code v
    change used k ≤ j.val at hj
    have hk : k < (layout t).count := by simpa [k,Layout.count,(headers t).alphabet.1] using key_lt u v
    have owner := ((headers t).owner_eq u v side).trans ((congrArg number own).trans (headers t).site.symm)
    have run := tests t k hk side owner (j.val-used k) (by rw [width t k hk side]; have := j.isLt; omega)
    rw [(headers t).source_eq u v side] at run
    simpa only [← show k = code u*d^(n+1)+code v from rfl,Nat.add_sub_of_le hj] using run
  · intro tests t k hk side owner j hj
    have bound : k < d^(n+1)*d^(n+1) := by simpa [Layout.count,(headers t).alphabet.1] using hk
    obtain ⟨u,v,rfl⟩ := key_surj bound
    rw [(headers t).source_eq u v side]
    refine tests t u v side ?_ ⟨_,?_⟩ ?_
    · apply number.injective
      exact ((headers t).owner_eq u v side).symm.trans (owner.trans (headers t).site)
    · rw [width _ _ hk side] at hj
      omega
    · exact Nat.le_add_right ..

open Crossing Physical NativeIntervals

/-- With the true directed interval image and scattered endpoint banks, the native
checks are precisely both zero pins outside the embedded live cable intervals. -/
theorem valid_iff_pins {D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    {N : Network D P bits} {cell : N.Site → Cell} {interval : NativeIntervals.Layout}
    {before dir : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin interval.count}
    {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {hz : d^(n+1) = interval.alphabet}
    (rows : PhysicalRows N cell interval before ord row cells label (productCode n d interval.alphabet hz))
    (image : interval.Image before interval.count dir) (cap)
    {layout : Team → Padding.Layout} {memory : Team → ℕ → ℕ}
    {single : SingleSlot n d blocks (h*b) → Bool} {ends : Packet n d blocks → Ends n → Fin (h*b) → Bool}
    (banks : EndBanks i group (fun t => (layout t).packets) (fun t => (layout t).singles) memory single ends K s)
    (headers : ∀ t, TailHeader i group number t (layout t) (memory t)
      (fun k => dir (interval.widths+k)) blocks b h K s) :
    (∀ t, (layout t).Valid (memory t)) ↔
      ∀ q ∉ Set.range (packedSlotEmbedding N cell ord label blocks (h*b) cap),
        readEnd single ends false q = false ∧ readEnd single ends true q = false :=
  (valid_iff_tailTests headers).trans (tailTests_iff rows image cap banks)

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedBudget

/-! # Physical site time with per-call trusted clock reset and cleanup

A private call pays for its actual bit string, its independently reset timer,
the physical tape interpreter and cleanup. The sum of these charges is covered
by the local logical block time. The site pays the clock-generation startup once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedBudget

open VPVNP TeamPrivateTape TeamSite.Processor TeamPrivateMeterCall Filter

/-- Fixed constant for the concrete timed macro and its two dispatch jumps. -/
def meterCoefficient (m g : ℕ) := (2*g+4)+(2*g+9)+(3*((m+1)*g)+2)+(2*((m+1)*g)+12)

/-- The actual clocked stack run, including the two outer jumps, is bounded in its
original input size and the inclusive source timer. -/
theorem meter_steps {Q Γ : Type} {m g : ℕ} (M : Macro Q Γ m g) (mark : Γ) (bs : List Bool)
    (N : ℕ) {steps choices out u}
    (native : TeamPrivateFragment.Run (trackTable M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table))
      steps M.start (timedInput M mark bs N) choices out u) (cap : steps ≤ N+1) :
    TeamPrivateMeterCall.steps bs N steps u+2 ≤ meterCoefficient m g*(N+1+bs.length) := by
  let total := N+1+bs.length
  have data : bs.length ≤ total := by dsimp [total]; omega
  have reset : N ≤ total := by dsimp [total]; omega
  have exec : steps ≤ total := cap.trans (Nat.le_add_right ..)
  have unit : 1 ≤ total := by dsimp [total]; omega
  have head := TeamPrivateMeterCall.steps_le M mark bs N native
  calc
    _ ≤ (2*g+4)*bs.length+(2*g+9)*N+steps*(3*((m+1)*g)+2)+(2*((m+1)*g)+12) := by omega
    _ ≤ (2*g+4)*total+(2*g+9)*total+(3*((m+1)*g)+2)*total+(2*((m+1)*g)+12)*total := by
      apply Nat.add_le_add
      · apply Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ data) (Nat.mul_le_mul_left _ reset))
        rw [Nat.mul_comm steps]
        exact Nat.mul_le_mul_left _ exec
      · simpa using Nat.mul_le_mul_left (2*((m+1)*g)+12) unit
    _ = _ := by simp [meterCoefficient,Nat.add_mul,total]

/-- At most one timed call is charged per source instruction. A burst of `q` words
contributes exactly `q*w` input bits in the physical word spelling. -/
def calls {w : ℕ} (K N : ℕ) (es : List (TeamRAM.Event w)) : ℕ :=
  (es.map fun z => K*(N+1+z.action.extra*w)).sum

/-- All private resets and burst moves are covered by the same logical charge used by the scheduler. -/
theorem calls_le {w : ℕ} (K N : ℕ) (es : List (TeamRAM.Event w)) :
    calls K N es ≤ TeamTapeHandoff.cost es * (K*(N+1+w)) := by
  induction es with
  | nil => simp [calls,TeamTapeHandoff.cost,RAMBuckets.cost]
  | cons z es ih =>
    change K*(N+1+z.action.extra*w)+calls K N es ≤ (1+z.action.extra+TeamTapeHandoff.cost es)*_
    rw [Nat.add_mul]
    apply Nat.add_le_add _ ih
    rw [Nat.mul_left_comm (1+z.action.extra) K]
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]
    omega

/-- The clock for the actual instruction block with metered private callbacks.
Charging the original instruction loop as well includes all register guards,
record emission, finite-PC handoffs and the terminal fetch. -/
def body {w : ℕ} (m g K N : ℕ) (es : List (TeamRAM.Event w)) :=
  Row.nativeCost w m g (N+1) es + calls K N es

/-- A pointwise bound at the paper's exact per-private-call cutoff, independent of
the number or placement of the calls within the block. -/
theorem body_le {w n : ℕ} (m g K : ℕ) (es : List (TeamRAM.Event w)) (hn : 1 ≤ n)
    (width : w ≤ n) (charge : TeamTapeHandoff.cost es ≤ n) :
    body m g K (n^25) es ≤ (Work.coefficient m g+4500+3*K)*n^26 := by
  have p : n ≤ n^25 := Nat.le_self_pow (by decide) n
  have c : n^25+1+w ≤ 3*n^25 := by omega
  have overhead := (calls_le K (n^25) es).trans (Nat.mul_le_mul charge (Nat.mul_le_mul_left K c))
  have coef : n*(K*(3*n^25)) = (3*K)*n^26 := by ring
  exact (Nat.add_le_add (Work.chunk_budget_le m g es hn width le_rfl charge)
    (overhead.trans_eq coef)).trans_eq (Nat.add_mul _ _ _).symm

/-- The entire concrete row fits under the inner site clock, leaving room for the
trusted input-dependent `n^25`-timer preparation within the outer `n^36` horizon. -/
theorem eventually_row (r k m g K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {w d e dataLength : ℕ} (es : List (TeamRAM.Event w)) (rowCount : ℕ) (last : Bool),
      w+1 ≤ n → 2^e ≤ n → 2+e+d ≤ n → dataLength ≤ n → TeamTapeHandoff.cost es ≤ n →
      let t := Budget.total r k n d e w dataLength (body m g K (n^25) es) rowCount last
      t ≤ n^35 ∧ t+TeamClocked.prepSteps 25 n ≤ n^36 := by
  filter_upwards [eventually_ge_atTop 4000010,eventually_ge_atTop (r+2),eventually_ge_atTop (k+8),
    eventually_ge_atTop (Work.coefficient m g+4500+3*K),TrustedClock.eventually_prep_room] with n big hr hk coeff prep
  intro w d e dataLength es rowCount last hw capacity dim data charge t
  have positive : 1 ≤ n := by omega
  have inner := (body_le m g K es positive (by omega) charge).trans (Nat.mul_le_mul_right (n^26) coeff)
  have fit : body m g K (n^25) es ≤ n^28 := by
    apply inner.trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right positive (by decide)
  have spent : t ≤ n^35 := (Budget.total_le rowCount last big hr hk hw capacity dim data fit).trans
    (Nat.pow_le_pow_right positive (by decide))
  exact ⟨spent,(Nat.add_le_add_right spent _).trans prep⟩

end TeamSite.TimedBudget

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAHeaderSpelling

/-! # The compact physical spelling of the cube declaration

The coordinate is followed by one fixed-width word for each genuine unordered
pair and cut. Dense lower-triangle entries consume no bits. The field positions
in this spelling are those used by the native decoder on the actual copy of
the common header, immediately following the geometry profile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open Physical RoutingISA RoutingISA.CubeLengths TeamContraction.JointHeader VPVNP.BurstRAM

variable {n d cap w : ℕ}

/-- The little-endian word of one genuine symbol-pair entry at a dense index. -/
def field (f : Broadcast n d cap) (t : Fin (d*d*(n+1))) : Physical.Code (cap+1) :=
  let p := (entryOrder d (n+1)).symm t
  f.2 (Sym2.mk p.1.1 p.1.2) p.2

/-- Bits emitted at one dense index, with an empty block below the diagonal. -/
def chunk (f : Broadcast n d cap) (t : Fin (d*d*(n+1))) : List Bool :=
  if upper d (n+1) t.val then List.ofFn (field f t) else []

/-- The concatenation of the first `k` row-major entry chunks. -/
def rowBits (f : Broadcast n d cap) : ℕ → List Bool
  | 0 => []
  | k+1 => rowBits f k ++ if hk : k < d*d*(n+1) then chunk f ⟨k,hk⟩ else []

/-- Compact bit spelling of one raw cube broadcast. -/
def spelling (f : Broadcast n d cap) : List Bool :=
  List.ofFn f.1 ++ rowBits f (d*d*(n+1))

/-- The prefix bit length counts exactly the genuine upper-triangle fields. -/
theorem length_rowBits (f : Broadcast n d cap) (k : ℕ) (hk : k ≤ d*d*(n+1)) :
    (rowBits f k).length = fieldsBefore d (n+1) k * Nat.clog 2 (cap+1) := by
  induction k with
  | zero => simp [rowBits, fieldsBefore]
  | succ k ih =>
    have hlt : k < d*d*(n+1) := hk
    by_cases h : upper d (n+1) k <;> simp [rowBits,hlt,chunk,h,ih hlt.le,fieldsBefore,Nat.add_mul]

private theorem earlier {f : Broadcast n d cap} {k l : ℕ} (hkl : k ≤ l) {m : Memory w} {base : ℕ}
    (h : FlatAt m base (rowBits f l)) : FlatAt m base (rowBits f k) := by
  induction hkl with
  | refl => exact h
  | step _ ih => exact ih h.left

private theorem ofFn_bit (hw : 0 < w) {m : Memory w} {source len : ℕ} {bits : Fin len → Bool}
    (h : FlatAt m source (List.ofFn bits)) (j : Fin len) :
    readings m (source+j.val) = (bits j).toNat := by
  have e := h ⟨j.val,by simp⟩
  change (m _).val = _
  rw [show m (source+j.val) = DiagonalResidueRAM.word w (bits j).toNat by simpa using e]
  exact DiagonalResidueRAM.word_val w _ ((Bool.toNat_le _).trans_lt (Nat.one_lt_two_pow hw.ne'))

/-- Actual copied physical bits of the leading coordinate field. -/
theorem coordinate_bits (hw : 0 < w) {f : Broadcast n d cap} {m : Memory w} {source : ℕ}
    (h : FlatAt m source (spelling f)) (j : Fin (Nat.clog 2 (n+1))) :
    readings m (source+j.val) = (f.1 j).toNat :=
  ofFn_bit hw h.left j

/-- Actual copied physical bits of a row field, read by the native cursor. -/
theorem row_bits (hw : 0 < w) {f : Broadcast n d cap} {m : Memory w} {source : ℕ}
    (h : FlatAt m source (spelling f)) (t : Fin (d*d*(n+1))) (hu : upper d (n+1) t.val)
    (j : Fin (Nat.clog 2 (cap+1))) :
    readings m (fieldStart source d (n+1) (Nat.clog 2 (n+1)) (Nat.clog 2 (cap+1)) t.val+j.val) =
      (field f t j).toNat := by
  have hrows : FlatAt m (source+Nat.clog 2 (n+1)) (rowBits f (d*d*(n+1))) := by
    simpa only [List.length_ofFn] using (FlatAt.right (xs := List.ofFn f.1) (ys := rowBits f _) h)
  have hp := earlier (k := t.val+1) t.isLt hrows
  rw [rowBits, dite_eq_left t.isLt] at hp
  have hc := FlatAt.right hp
  simpa only [chunk,ite_eq_left hu,length_rowBits f t.val t.isLt.le,fieldStart] using ofFn_bit hw
    (show FlatAt m ((source+Nat.clog 2 (n+1))+(rowBits f t.val).length) (List.ofFn (field f t)) by
      simpa only [chunk,ite_eq_left hu] using hc) j

/-- The native unsigned decoder recovers exactly the corresponding raw code. -/
theorem read_bits {mem : ℕ → ℕ} {source limit : ℕ} {code : Physical.Code limit}
    (h : ∀ j, mem (source+j.val) = (code j).toNat) :
    (SelectorRead.decoded mem source (Nat.clog 2 limit)).val = readCode limit code := by
  have e : (fun j : Fin (Nat.clog 2 limit) => decide (mem (source+j.val) = 1)) = code := by
    funext j
    rw [h]
    cases code j <;> rfl
  simp only [SelectorRead.decoded,readCode,e]

/-- The dynamic bit decoder is reading the copied evaluation-mode header after
the geometry prefix and before the terminal subtotal fields. -/
theorem from_common_header {f : Broadcast n d cap} {m : Memory w} {base : ℕ} (geometry : List Bool)
    (claims : List (List Bool)) (extra : ℕ)
    (h : FlatAt m base (TeamContraction.JointHeader.padded
      (TeamContraction.JointHeader.spelling (geometry++spelling f) claims) extra)) :
    FlatAt m (base+1+geometry.length) (spelling f) := by
  have h₁ := FlatAt.left (xs := TeamContraction.JointHeader.spelling (geometry++spelling f) claims) h
  have h₂ : FlatAt m (base+1) ((geometry++spelling f)++claims.flatten) :=
    FlatAt.right (xs := [true]) h₁
  exact h₂.left.right

end Cube.DeclarationBits

end BorderVNP
end Computability
end OAI

end
