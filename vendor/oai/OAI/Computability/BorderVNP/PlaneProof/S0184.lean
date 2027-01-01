module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0175
public import OAI.Computability.BorderVNP.PlaneProof.S0166
public import OAI.Computability.BorderVNP.PlaneProof.S0130
public import OAI.Computability.BorderVNP.PlaneProof.S0176
public import OAI.Computability.BorderVNP.PlaneProof.S0167
public import OAI.Computability.BorderVNP.PlaneProof.S0091
public import OAI.Computability.BorderVNP.PlaneProof.S0098
public import OAI.Computability.BorderVNP.PlaneProof.S0158
public import OAI.Computability.BorderVNP.PlaneProof.S0105
public import OAI.Computability.BorderVNP.PlaneProof.S0141
public import OAI.Computability.BorderVNP.PlaneProof.S0177
public import OAI.Computability.BorderVNP.PlaneProof.S0159

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TransmissionReady

/-!
# Actual bit acceptance on a scheduled native range

The only physical data test beyond the address and allocation conditions is the
sender's equality between the prepared source word and its exterior-link bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The destinations written in each active role fit and do not overlap the routing
frame, prefix table, or oriented-load table. Other regions need no allocation here. -/
def Range.scheduleSeparated (r : Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) (teams : ℕ) : Prop :=
  ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
    (r.bank self d).val+r.width.val ≤ 2^w ∧
      ∀ a, scheduleRead (readings pub) (readings m) teams a →
        a < (r.bank self d).val ∨ (r.bank self d).val+r.width.val ≤ a

/-- Every selected role and every genuine in-range offset has safe endpoint arithmetic.
This includes intermediate memory after all earlier updates in this range. -/
theorem Range.arithmeticSafe_of_tables {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m : Memory w} {r : Range w} (a : Schedule f width pub m)
    (span : ScheduledRange f width r) (self : Word w) (hs : self.val = f.team)
    (sep : r.scheduleSeparated self pub m f.teams) : r.arithmeticSafe self pub m := by
  intro mode sel bits j hj t row _ _ _ hjreg
  have h11 : r.bank self 11 = r.width := rfl
  have hk : j ≤ (r.bank self 11).val := h11 ▸ hj.le
  have keep := rangeMemory_keepsSchedule (R := f.teams) mode pub (r.bank self) m bits j hk
    (fun d hd => h11 ▸ (sep mode sel d hd).1)
    (fun addr haddr d hd => h11 ▸ (sep mode sel d hd).2 addr haddr)
  have hjw : j < 2^w := hj.trans r.width.isLt
  apply Role.addressSafe_of_schedule (a.of_keeps keep) span self hs mode sel t row
  simpa only [hjreg, Fin.val_ofNat, Nat.mod_eq_of_lt hjw] using hj

/-- Address of the physical relay bit against which a data sender compares its origin,
computed from the ordinal and the real immutable offset tables. -/
def Range.senderAddress (r : Range w) (pub : Arg → Word w) (m : Memory w) (j : ℕ) : ℕ :=
  let p := readings pub
  let a := readings m
  let me := frameField p a 0
  let R := frameField p a 1
  let ordinal := r.ordinal.val+j
  routedAddress p a me (endpointRelay R me r.teamB.val ordinal) r.teamB.val (ordinal/(R-2))

/-- A sending data row must agree at every bit with the exterior endpoint words chosen
for this contraction. These are the actual fields tested by the native sender. -/
def Range.senderMatches (r : Range w) (self : Word w) (pub : Arg → Word w) (m : Memory w) : Prop :=
  r.selected self = some (some .sendData) → ∀ j < r.width.val,
    m (r.source.val+j) = m (r.senderAddress pub m j)

/-- A descriptor with either allowed kind always selects a well-defined action, including
a skipped action when the caller is neither of the two endpoints. -/
theorem Range.selected_of_kind (r : Range w) (self : Word w) (hk : r.kind = 0 ∨ r.kind = 1) :
    ∃ role, r.selected self = some role := by
  change ∃ role : Option Role, (if r.kind = 0 then
    (if self = r.teamA then (if r.teamA = r.teamB then some (some .sharedHere) else some (some .receiveA))
     else (if self = r.teamB then some (some .receiveB) else some none))
    else if r.kind = 1 then
      (if self = r.teamA then (if r.teamA = r.teamB then some (some .dataHere) else some (some .sendData))
       else (if self = r.teamB then some (some .receiveB) else some none))
    else none) = some role
  split_ifs <;> simp_all

private theorem sender_check {pub : Arg → Word w} {m : Memory w} {r : Range w}
    {self : Word w} {t : Bank w} {j : ℕ} (row : rangeBank t = r)
    (hj : j < r.width.val) (h16 : t 16 = Fin.ofNat _ j)
    (fit : r.source.val+r.width.val ≤ 2^w)
    (sel : r.selected self = some (some .sendData)) (hmatch : r.senderMatches self pub m) :
    m (t 12+t 16).val = m (endpointNat 10 pub t m) := by
  have src : (t 12).val = r.source.val := congrArg (fun (s : Range w) => s.source.val) row
  have peer : (t 10).val = r.teamB.val := congrArg (fun (s : Range w) => s.teamB.val) row
  have ord : (t 15).val = r.ordinal.val := congrArg (fun (s : Range w) => s.ordinal.val) row
  have cursor : (t 16).val = j := by rw [h16, Fin.val_ofNat, Nat.mod_eq_of_lt (hj.trans r.width.isLt)]
  rw [Fin.val_add, src, cursor, Nat.mod_eq_of_lt (by omega), endpointNat_eq]
  simpa only [ord, cursor, peer, Range.senderAddress] using hmatch sel j hj

/-- Concrete table bounds and disjoint destinations imply the exact row acceptance
hypothesis of the native forward interpreter, whenever the prescribed sender check holds. -/
theorem Range.allowed_of_tables {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m : Memory w} {r : Range w} (a : Schedule f width pub m)
    (span : ScheduledRange f width r) (self : Word w) (hs : self.val = f.team)
    (kind : r.kind = 0 ∨ r.kind = 1) (sep : r.scheduleSeparated self pub m f.teams)
    (sourceFit : r.selected self = some (some .sendData) → r.source.val+r.width.val ≤ 2^w)
    (hmatch : r.senderMatches self pub m) (bits : ℕ → Bool) : r.allowed self pub m bits := by
  have safe := r.arithmeticSafe_of_tables a span self hs sep
  obtain ⟨role,select⟩ := r.selected_of_kind self kind
  refine ⟨role,select,?_⟩
  rintro mode rfl j hj t row team one zero cursor
  have harith := safe mode select bits j hj t row team one zero cursor
  cases mode with
  | sendData =>
    rw [rangeMemory_send] at harith ⊢
    exact ⟨harith, sender_check row hj cursor (sourceFit select) select hmatch⟩
  | receiveA | receiveB | dataHere | sharedHere => exact harith

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionScheduled

/-! # The scheduled transmission ranges read from the native table image -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

/-- The stored pair widths, indexed by team numbers in the physical frame. -/
def tableWidth (l : TableLayout) (row : ℕ → TableRow) {R : ℕ} (teams : R = l.teams)
    (u v : Fin R) : ℕ :=
  l.widthMatrix row (u.cast teams) (v.cast teams)

/-- The actual row popped at the two word cursors, before any payload writes. -/
def tableRange {w : ℕ} (l : TableLayout) (m : Memory w) (i : ℕ) : Range w :=
  rangeAt m (cursorAt (Fin.ofNat _ l.records) 7 i) (cursorAt (Fin.ofNat _ l.ordinals) 1 i)

/-- The checked offset table, physical frame and the two-direction capacity of
each block supply the complete native transmission schedule. -/
theorem Schedule.of_table {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (f : BroadcastFrame) (im : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (teams : f.teams = l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity) :
    Schedule f (tableWidth l row teams) pub m := by
  obtain ⟨tripleFit,pairFit⟩ := image.directoryFits al (readings pub) hf loaded
  rcases f with ⟨team,R,processors,literal,link,header,dst⟩
  change R = l.teams at teams
  subst R
  exact ⟨im,fit,image.addressTables al (readings pub) hf loaded,tripleFit,pairFit,
    fun v _ => capacity ⟨team,fit.own⟩ v⟩

private theorem addFieldVal {w : ℕ} (base : Word w) (k : ℕ) (h : base.val+k < 2^w) :
    (base + Fin.ofNat _ k).val = base.val+k := by
  rw [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^w), Nat.mod_eq_of_lt h]

private theorem cursorVal {w : ℕ} (base stride i : ℕ) (h : base + i*stride < 2^w) :
    (cursorAt (Fin.ofNat _ base : Word w) (Fin.ofNat _ stride) i).val = base + i*stride := by
  induction i with
  | zero =>
    simp only [cursorAt, zero_nsmul, add_zero, Nat.zero_mul] at h ⊢
    exact Nat.mod_eq_of_lt (by omega)
  | succ i ih =>
    rw [Nat.succ_mul] at h ⊢
    have prior := ih (by omega)
    rw [cursorAt, succ_nsmul, ← add_assoc]
    change (cursorAt (Fin.ofNat _ base : Word w) (Fin.ofNat _ stride) i + Fin.ofNat _ stride).val = _
    rw [addFieldVal _ _ (by omega), prior, Nat.add_assoc]

/-- After scheduling, the actual two-cursor load returns the kind, original
endpoint numbers, recorded bit length, and the newly computed ordinal for this row. -/
theorem tableRange_fields {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m)) (al : l.Allocated w)
    (initial : l.recordsMatch row before) {i : ℕ} (hi : i < l.count) :
    let r := tableRange l m i
    r.kind.val = (row i).kind ∧ r.teamA.val = (row i).first ∧ r.teamB.val = (row i).second ∧
      r.width.val = (row i).width ∧ r.ordinal.val = l.ordinal row i := by
  let base : Word w := cursorAt (Fin.ofNat _ l.records) 7 i
  let ord : Word w := cursorAt (Fin.ofNat _ l.ordinals) 1 i
  have hf : 7*i+l.records+3 < 2^w := al.address (l.contains_record hi (by decide : 3 < 7))
  have hb : base.val = 7*i+l.records := by
    have hfit : l.records + i*7 < 2^w := by omega
    calc
      base.val = l.records+i*7 := cursorVal l.records 7 i hfit
      _ = 7*i+l.records := by omega
  have ho : ord.val = l.ordinals+i := by
    have hfit : l.ordinals + i < 2^w := al.address (l.contains_offset (a := .ordinals) hi)
    calc
      ord.val = l.ordinals+i*1 := cursorVal l.ordinals 1 i (by simpa only [Nat.mul_one] using hfit)
      _ = l.ordinals+i := by rw [Nat.mul_one]
  have addr (k : ℕ) (hk : k ≤ 3) : (base + Fin.ofNat _ k).val = 7*i+l.records+k :=
    (addFieldVal base k (by omega)).trans (congrArg (· + k) hb)
  have record (k : ℕ) (hk : k ≤ 3) : readings m (7*i+l.records+k) = before (7*i+l.records+k) := by
    have h := l.contains_record hi (by omega : k < 7)
    exact image.outside _ (al.separate .records .widths _ (by decide) h)
      (al.separate .records .ordinals _ (by decide) h) (al.separate .records .offsets _ (by decide) h)
      (al.separate .records .used _ (by decide) h)
  change readings m base.val = _ ∧ readings m (base+Fin.ofNat _ 1).val = _ ∧ readings m (base+Fin.ofNat _ 2).val = _ ∧
    readings m (base+Fin.ofNat _ 3).val = _ ∧ readings m ord.val = _
  rw [addr 1 (by decide), addr 2 (by decide), addr 3 (by decide), ho,
    record 1 (by decide), record 2 (by decide), record 3 (by decide), image.ordinals i hi, hb]
  have keep := record 0 (by decide)
  simp only [Nat.add_zero] at keep
  exact ⟨keep.trans (initial i hi).1,(initial i hi).2.1,(initial i hi).2.2.1,(initial i hi).2.2.2,rfl⟩

/-- The kind actually loaded by the evaluator is one of the two legal word tags. -/
theorem tableRange_valid_kind {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m)) (al : l.Allocated w)
    (rowsFit : l.RowsFit w row) (initial : l.recordsMatch row before) {i : ℕ} (hi : i < l.count) :
    (tableRange l m i).kind = 0 ∨ (tableRange l m i).kind = 1 := by
  have kind := (tableRange_fields image al initial hi).1
  have bound := (rowsFit.labels i hi).1
  have oneFits : 1 < 2^w := by have := al.teamCount; have := al.teamsFit; omega
  rcases Nat.lt_or_ge (row i).kind 1 with h | h
  · exact Or.inl (Fin.ext (kind.trans (by omega : (row i).kind = 0)))
  · apply Or.inr
    apply Fin.ext
    rw [kind, Fin.val_one', Nat.mod_eq_of_lt oneFits]
    omega

/-- Each concrete two-cursor range in the physical scheduler output satisfies the
pair demand and word-space bounds used by every bit of the transmission scan. -/
theorem ScheduledRange.of_table {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m)) (al : l.Allocated w)
    (rowsFit : l.RowsFit w row) (initial : l.recordsMatch row before)
    (f : BroadcastFrame) (teams : f.teams = l.teams) {i : ℕ} (hi : i < l.count) :
    ScheduledRange f (tableWidth l row teams) (tableRange l m i) := by
  rcases f with ⟨team,R,processors,literal,link,header,dst⟩
  change R = l.teams at teams
  subst R
  let r := tableRange l m i
  obtain ⟨_,ha,hb,hw,ho⟩ := tableRange_fields image al initial hi
  have first : r.teamA.val < l.teams := ha ▸ (rowsFit.labels i hi).2.1
  have second : r.teamB.val < l.teams := hb ▸ (rowsFit.labels i hi).2.2
  let u : Fin l.teams := ⟨r.teamA.val,first⟩
  let v : Fin l.teams := ⟨r.teamB.val,second⟩
  have ne (h : r.teamA ≠ r.teamB) : (row i).first ≠ (row i).second :=
    fun e => h (Fin.ext (ha.trans (e.trans hb.symm)))
  have bound (h : r.teamA ≠ r.teamB) : r.ordinal.val + r.width.val ≤
      l.pairWidth row l.count (l.pairKey (row i).first (row i).second) := by
    rw [show r.ordinal.val = _ from ho, show r.width.val = _ from hw]
    exact l.ordinal_add_width_le row hi (ne h)
  refine ⟨first,second,?_,fun h => (bound h).trans
    ((l.pairWidth_le_sum row le_rfl _).trans rowsFit.widths.le)⟩
  intro h
  have huv : u ≠ v := fun e => h (Fin.ext (show u.val = v.val from congrArg Fin.val e))
  change _ ≤ Routing.demand (l.widthMatrix row) u v
  rw [Routing.demand, ite_eq_right huv]
  have mono : Monotone (@Fin.val l.teams) := fun _ _ e => e
  simpa only [TableLayout.widthMatrix, TableLayout.pairKey, mono.map_min, mono.map_max,
    show u.val = (row i).first from ha, show v.val = (row i).second from hb] using bound h

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeDirectedIntervalPrepare

/-! # Setting up and running the directed interval pass on the real public frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Complete native program for the ordered-pair intervals at the beginning of Section 8.2. -/
def prepare : Code := .seq init cablePass

/-- Exact postcondition and a linear cost in the square label array and number of
cable descriptors. The cost is independent of the sum of the cable widths. -/
theorem run_prepare {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : (pub 0).val = l.frame) (fields : l.Fields (readings m)) :
    BoundedRun pub macros prepare s m (setup.slots + (4*l.alphabet^2+2) + (2+l.count*(cableStep.slots+1)))
      (fun z => l.Ready z ∧ l.Image (readings m) l.count z.mem) := by
  apply (run_init pub macros l s m fit hf fields).seq
  intro u mu hu
  exact run_cablePass pub macros l (readings m) fit u mu hu.1 (by rw [show readings mu = _ from hu.2]; exact cleared_image l _)

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeSharedRowsPass

/-! # Sparse native enumeration of all and only distinct symbol-pair lists -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Emit one triangular row of the public symbol-pair matrix. -/
def outerStep : Code := .seq (.copy 14 0) (.seq (.whileLt 14 13 emitPair) (.binary .add 13 13 1))

/-- The group-pair array is built without a scan of the packet population. -/
def pass : Code := .seq (.block [.copy 13 0,.copy 15 12]) (.whileLt 13 3 outerStep)

/-- The prefix before beginning outer symbol `t`. -/
structure OuterState (l : Layout) (before : ℕ → ℕ) (t : ℕ) (z : NatState) : Prop where
  /-- Public configuration registers. -/
  ready : l.Ready z
  /-- Outer symbol counter. -/
  outer : z.reg 13 = t
  /-- Free descriptor cursor at the beginning of the new triangular row. -/
  cursor : z.reg 15 = l.rowIndex 0 t
  /-- Actual fields of the emitted symbol pairs. -/
  image : l.Image before (l.rowIndex 0 t) z.mem

private theorem outer_next (l : Layout) (t : ℕ) : l.rowIndex t t = l.rowIndex 0 (t+1) := by
  simp [Layout.rowIndex,choose_succ_two,Nat.add_assoc]

private theorem run_outer {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {t : ℕ} (ht : t < l.groups)
    (bank : Bank w) (m : Memory w) (st : OuterState l before t (.ofWords bank m)) :
    BoundedRun pub macros outerStep bank m (3 + l.groups*(loadFields.slots+storeFields.slots+1))
      (OuterState l before (t+1)) := by
  have regs (i : ℕ) (z : NatState) (hi : LoopState l before i t z) :
      z.reg 14 = i ∧ z.reg 13 = t := ⟨hi.inner,hi.outer⟩
  have step (i : ℕ) (hi : i < t) (s : Bank w) (mu : Memory w) (hz : LoopState l before i t (.ofWords s mu)) :=
    run_emitPair pub macros l before fit hi ht s mu hz
  have start := (Code.copy 14 0).runFixed pub macros bank m trivial
  have after (u : Bank w) (mu : Memory w) (hu : LoopState l before t t (.ofWords u mu)) :
      BoundedRun pub macros (.binary .add 13 13 1) u mu 1 (OuterState l before (t+1)) := by
    have one : (u 1).val = 1 := hu.ready 1 (by decide)
    have pos : t+1 < 2^w := by have := fit.groupFit; omega
    have ct : (u 13).val = t := hu.outer
    have code := (Code.binary .add 13 13 1).runFixed pub macros u mu
      (by simpa [Code.fixedSafe,Code.safeReadOnly,addressOpFits,NatState.ofWords,readings,ct,one] using pos)
    apply code.mono le_rfl
    rintro z rfl
    refine ⟨hu.ready.fixed (c := .binary .add 13 13 1) (by decide) _,?_,?_,?_⟩
    · simp (config := {decide := true}) [Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,readings,ct,one]
    · simpa (config := {decide := true}) [← outer_next,Code.fixedEval,Code.evalNat] using hu.cursor
    · simpa only [← outer_next,Code.fixedEval] using hu.image
  have result := start.seq (b := .seq (.whileLt 14 13 emitPair) (.binary .add 13 13 1))
    (t := (t-0)*(loadFields.slots+storeFields.slots+1)+1+1) (Q := OuterState l before (t+1))
    (fun u mu hu => (run_counted_loop pub macros 14 13 emitPair t _ (fun i z => LoopState l before i t z)
      regs step 0 (Nat.zero_le _) u mu (by
        rw [hu]
        exact ⟨st.ready.fixed (c := .copy 14 0) (by decide) _, st.outer,st.ready 0 (by decide),st.cursor,st.image⟩)).seq after)
  apply result.mono _ fun _ => id
  change 1+((t-0)*(loadFields.slots+storeFields.slots+1)+1+1) ≤ _
  rw [Nat.sub_zero]
  have := Nat.mul_le_mul_right (loadFields.slots+storeFields.slots+1) ht.le
  omega

/-- Native execution appends one seven-word record per unordered distinct symbol pair.
The cost depends quadratically on the alphabet size, independently of the shared width. -/
theorem run_pass {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (bank : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (ready : l.Ready (.ofWords bank m)) :
    BoundedRun pub macros pass bank m (3 + l.groups*(3+l.groups*(loadFields.slots+storeFields.slots+1)+1))
      (OuterState l (readings m) l.groups) := by
  let setup := Code.block [.copy 13 0,.copy 15 12]
  have init := setup.runFixed pub macros bank m (by trivial)
  have regs (i : ℕ) (z : NatState) (hz : OuterState l (readings m) i z) : z.reg 13 = i ∧ z.reg 3 = l.groups :=
    ⟨hz.outer,hz.ready 3 (by decide)⟩
  have hi : l.Image (readings m) (l.rowIndex 0 0) (readings m) := by
    constructor
    · intro t ht s hs hlt
      simp [Layout.rowIndex] at hlt
      omega
    · exact fun _ _ => rfl
  have run := init.seq (b := .whileLt 13 3 outerStep)
    (t := (l.groups-0)*(3+l.groups*(loadFields.slots+storeFields.slots+1)+1)+1)
    (Q := OuterState l (readings m) l.groups) (fun u mu hu =>
      run_counted_loop pub macros 13 3 outerStep l.groups _ (OuterState l (readings m)) regs
        (fun _ ht s m hz => run_outer pub macros l _ fit ht s m hz) 0 (Nat.zero_le _) u mu (by
          rw [hu]
          refine ⟨ready.fixed (c := setup) (by decide) _,?_,?_,hi⟩
          · exact ready 0 (by decide)
          · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,Layout.rowIndex,Layout.regValue] using ready 12 (by decide)))
  apply run.mono _ fun _ => id
  change 2+((l.groups-0)*_+1) ≤ _
  rw [Nat.sub_zero]
  omega

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeGroupWeightImage

/-! # Exact memory image of the sparse histogram updates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

/-- Target symbol and additive increment of one public row. -/
def Phase.target (p : Phase) (l : Layout) (orig : ℕ → ℕ) (i : ℕ) := match p with
  | .init => i | .shared => i/l.groups | .data => l.symbol orig i

/-- Joint-weight increment for a declaration or incoming-cell descriptor. -/
def Phase.delta (p : Phase) (l : Layout) (orig : ℕ → ℕ) (i : ℕ) := match p with
  | .init => 0
  | .shared => 1000000*l.rowCharge orig i (i/l.groups)
  | .data => 1000000*orig (l.demands+i)

/-- Store the initial raw charge or add the incident contribution to its actual symbol. -/
def Phase.step (p : Phase) (l : Layout) (orig mem : ℕ → ℕ) (i : ℕ) :=
  let addr := l.weights + p.target l orig i
  Function.update mem addr (if p = .init then l.raw else mem addr+p.delta l orig i)

/-- Every target belongs to the actual alphabet. -/
theorem Phase.target_lt {l : Layout} {orig : ℕ → ℕ} (p : Phase) (hd : 0 < l.groups)
    {i : ℕ} (hi : i < p.count l) : p.target l orig i < l.groups := by
  cases p with
  | init => exact hi
  | shared => exact (Nat.div_lt_iff_lt_mul hd).2 hi
  | data => exact Nat.mod_lt _ hd

private theorem charge_target (p : Phase) (hp : p ≠ .init) (l : Layout)
    (orig : ℕ → ℕ) (i : ℕ) :
    p.value l orig (i+1) (p.target l orig i) =
      p.value l orig i (p.target l orig i) + p.delta l orig i := by
  cases p with
  | init => contradiction
  | shared =>
    simp [Phase.value,Phase.target,Phase.delta,TeamNative.scaledWeight,Layout.sharedTotal,
      Finset.sum_range_succ,Nat.mul_add]
    omega
  | data =>
    simp [Phase.value,Phase.target,Phase.delta,TeamNative.scaledWeight,Layout.dataTotal,
      Layout.dataCharge,Finset.sum_range_succ,Nat.mul_add]
    omega

/-- A total-word bound controls every intermediate additive update of the RAM pass. -/
theorem Image.incrementFits {p : Phase} {l : Layout} {orig mem : ℕ → ℕ} {i w : ℕ}
    (h : Image p l orig mem i) (f : l.Fits w orig) (hp : p ≠ .init) (hi : i < p.count l) :
    mem (l.weights+p.target l orig i)+p.delta l orig i < 2^w := by
  have ht := p.target_lt (orig := orig) f.positive hi
  rw [h.weights _ ht, ← charge_target p hp]
  exact (value_le_weight p hp _ _ hi).trans_lt (f.weightsFit _ ht)

/-- A single concrete store moves the exact histogram image to its next prefix. -/
theorem Image.advance {p : Phase} {l : Layout} {orig mem : ℕ → ℕ} {i : ℕ}
    (h : Image p l orig mem i) (hd : 0 < l.groups) (hi : i < p.count l) :
    Image p l orig (p.step l orig mem i) (i+1) := by
  have ht := p.target_lt (orig := orig) hd hi
  constructor
  · intro s hs
    by_cases he : s = p.target l orig i
    · subst s
      rw [Phase.step, Function.update_self]
      by_cases hp : p = .init
      · subst p
        simp [Phase.value,Phase.target]
      · rw [ite_eq_right hp, h.weights _ ht, ← charge_target p hp]
    · rw [Phase.step, Function.update_of_ne (show l.weights+s ≠ l.weights+p.target l orig i by omega),
        h.weights _ hs]
      cases p with
      | init =>
        change s ≠ i at he
        simp [Phase.value, show s < i+1 ↔ s < i by omega]
      | shared =>
        change s ≠ i/l.groups at he
        simp [Phase.value,Layout.sharedTotal,Finset.sum_range_succ,Layout.rowCharge,Ne.symm he]
      | data =>
        change s ≠ l.symbol orig i at he
        simp [Phase.value,Layout.dataTotal,Finset.sum_range_succ,Layout.dataCharge,Ne.symm he]
  · intro a ha
    rw [Phase.step,Function.update_of_ne (ha _ ht)]
    exact h.outside a ha

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeGroupWeightSemantic

/-! # Physical meaning of the native group-weight histogram

The native pass reads the crossing and selector lengths of every incident shared
list. A packed cell contributes its incoming data to its grouping symbol. The
raw term counts all original padded wires in packets and singletons meeting that
symbol, including the wires pinned to zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical RoutingISA.CubeLengths Finset

variable {l : Layout} {mem : ℕ → ℕ} {n blocks K h : ℕ}

/-- Public dimensions and table contents consumed by the three weight scans. -/
structure PhysicalImage (l : Layout) (mem : ℕ → ℕ) (blocks b K h : ℕ)
    (D : LengthDeclaration n l.groups) (label : Fin l.cells → Label (n+1) l.groups)
    {A : Type*} [Fintype A] (recv : A → Fin l.cells) (w : A → ℕ) : Prop where
  /-- Number of cube coordinates and the ordinal selected in the declaration. -/
  axes : l.axes = n+1
  axis : l.axis = D.1.val
  /-- The same crossing table as the physical length checks. -/
  rows : StoredRows mem l.rows D.2
  /-- Header length of the fixed-format selectors in one strict row. -/
  selectors : l.selectors = 2*blocks*(l.groups.choose 2)^n *
    VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h
  /-- Public padding dimensions. -/
  alphabet : l.alphabet = l.groups^(n+1)
  blockCount : l.blocks = blocks
  blockWidth : l.blockWidth = h*b
  /-- The actual little-endian product label of each packed cell. -/
  labels : ∀ c, mem (l.labels+c.val) = (finFunctionFinEquiv (label c)).val
  /-- Every incoming delivery contributes its actual width at its receiving cell. -/
  demands : ∀ c : Fin l.cells, mem (l.demands+c.val) = ∑ a, if recv a = c then w a else 0

variable {A : Type*} [Fintype A] {b : ℕ} {D : LengthDeclaration n l.groups}
variable {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
variable (image : PhysicalImage l mem blocks b K h D label recv w)
include image

private theorem row_word (s t : Fin l.groups) :
    mem (l.rowAddr s.val t.val) = D.2 (Sym2.mk s t) D.1 := by
  by_cases he : s ≤ t
  · have eq := image.rows s t D.1
    rw [entryOrder_val,ite_eq_left he] at eq
    simpa only [Layout.rowAddr,Nat.add_assoc,image.axes,image.axis,min_eq_left (show s.val ≤ t.val from he),max_eq_right (show s.val ≤ t.val from he)] using eq
  · have hle := le_of_not_ge he
    have eq := image.rows t s D.1
    rw [entryOrder_val,ite_eq_left hle] at eq
    simpa only [Layout.rowAddr,Nat.add_assoc,image.axes,image.axis,min_eq_right (show t.val ≤ s.val from hle),max_eq_left (show t.val ≤ s.val from hle),
      (show Sym2.mk t s = Sym2.mk s t from Sym2.eq_swap)] using eq

private theorem selector_word (s t : Fin l.groups) (hne : s ≠ t) :
    l.selectors = rowSelectorBits n l.groups blocks K h D.1 (Sym2.mk s t) := by
  rw [image.selectors]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (Owned.strict_rowSelectorBits K h D.1 ⟨(s,t),hlt⟩).symm
  · rw [(show Sym2.mk s t = Sym2.mk t s from Sym2.eq_swap)]
    exact (Owned.strict_rowSelectorBits K h D.1 ⟨(t,s),hgt⟩).symm

/-- All ordered row reads directed into one symbol give exactly the incident lists. -/
theorem PhysicalImage.shared_eq (s : Fin l.groups) :
    l.sharedTotal mem (l.groups*l.groups) s.val = incidentWidth blocks K h D s := by
  let value := fun p : Fin l.groups × Fin l.groups => if p.1 = s ∧ s ≠ p.2 then
    D.2 (Sym2.mk s p.2) D.1 + rowSelectorBits n l.groups blocks K h D.1 (Sym2.mk s p.2) else 0
  have read (q : Fin (l.groups*l.groups)) :
      l.rowCharge mem q.val s.val = value (finProdFinEquiv.symm q) := by
    let p : Fin l.groups × Fin l.groups := finProdFinEquiv.symm q
    have hf : p.1.val = q.val / l.groups := rfl
    have hs : p.2.val = q.val % l.groups := rfl
    change _ = value p
    simp only [Layout.rowCharge,← hf,← hs,ne_eq,Fin.val_inj,value]
    split
    · exact congrArg₂ Nat.add (row_word image s p.2) (selector_word image s p.2 ‹_ ∧ _›.2)
    · rfl
  calc
    l.sharedTotal mem (l.groups*l.groups) s.val = ∑ q : Fin (l.groups*l.groups), l.rowCharge mem q.val s.val :=
      (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ p, value p := Fintype.sum_equiv finProdFinEquiv.symm _ _ read
    _ = incidentWidth blocks K h D s := by
      rw [Fintype.sum_prod_type, Fintype.sum_eq_single s]
      · apply sum_congr rfl
        intro t _
        by_cases hst : s = t <;> simp [value,hst]
      · intro t ht
        simp [value,ht]

/-- The native division and remainder read the chosen coordinate of the actual label. -/
theorem PhysicalImage.symbol_eq (c : Fin l.cells) :
    l.symbol mem c.val = (label c D.1).val := by
  rw [Layout.symbol,image.labels,Layout.place,image.axis]
  exact congrArg (fun f : Label (n+1) l.groups => (f D.1).val)
    (finFunctionFinEquiv.symm_apply_apply (label c))

/-- All cell-demand reads for a group count exactly the bits delivered to it. -/
theorem PhysicalImage.data_eq (s : Fin l.groups) :
    l.dataTotal mem l.cells s.val = incomingWidth label recv w D.1 s := by
  change (∑ c ∈ range l.cells, l.dataCharge mem c s.val) = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Layout.dataCharge,image.symbol_eq,Fin.val_inj,image.demands]
  have summands (c : Fin l.cells) :
      (if label c D.1 = s then ∑ a, if recv a = c then w a else 0 else 0) =
        ∑ a, if recv a = c then (if label (recv a) D.1 = s then w a else 0) else 0 := by
    by_cases hc : label c D.1 = s
    · rw [ite_eq_left hc]
      apply sum_congr rfl
      intro a _
      by_cases ha : recv a = c <;> simp [ha,hc]
    · rw [ite_eq_right hc]
      symm
      apply sum_eq_zero
      intro a _
      by_cases ha : recv a = c <;> simp [ha,hc]
  simp_rw [summands]
  rw [sum_comm]
  simp [incomingWidth]

/-- Closed header arithmetic counts the actual padded wires touching the symbol. -/
theorem PhysicalImage.raw_eq (s : Fin l.groups) :
    l.raw = groupRaw (blocks*(h*b)) D.1 s := by
  have hd : 0 < l.groups := Nat.zero_lt_of_lt s.isLt
  have cancel : l.groups^(n+1)/l.groups = l.groups^n := by
    rw [pow_succ, Nat.mul_div_cancel _ hd]
  rw [Layout.raw,image.alphabet,image.blockCount,image.blockWidth,cancel,groupRaw_eq]

/-- The millionfold native weight equals the paper's three actual costs. -/
theorem PhysicalImage.weight_eq (s : Fin l.groups) :
    l.weight mem s.val = TeamNative.scaledWeight (incidentWidth blocks K h D s)
      (incomingWidth label recv w D.1 s) (groupRaw (blocks*(h*b)) D.1 s) := by
  rw [Layout.weight,image.shared_eq,image.data_eq,image.raw_eq s]

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeSharedRowsCharge

/-! # Total group charge for the emitted strict-pair records of Section 8.2 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open Physical VPVNP.MotifBase
variable {n d blocks K h : ℕ}

/-- The strict rows exhaust the selected cut width and all packet selectors.
The omitted diagonal rows have no selector or crossing bit on this cut. -/
theorem sum_reserved (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (hp : passesLengths b s select D) :
    (∑ p : Symbols d, reserved blocks K h D p) = cutWidth b s select (chosen b s select) +
      Fintype.card (Packet n d blocks)*VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h := by
  rw [← reserved_sum b s select D hp]
  let f (p : Symbols d) := Sym2.sortEquiv.symm ⟨p.val,p.property.le⟩
  have inj : Function.Injective f := by
    intro p q eq
    exact Subtype.ext (congrArg (fun x : {q : Fin d × Fin d // q.1 ≤ q.2} => x.val) (Sym2.sortEquiv.symm.injective eq))
  apply Fintype.sum_of_injective f inj
  · intro r hr
    let v := Sym2.sortEquiv r
    have eq : Sym2.mk v.val.1 v.val.2 = r := Sym2.sortEquiv.symm_apply_apply r
    have diag : r.IsDiag := by
      rw [← eq,Sym2.mk_isDiag_iff]
      apply v.property.antisymm
      by_contra! lt
      exact hr ⟨⟨v.val,lt⟩,eq⟩
    have d0 : D.2 r D.1 = 0 := by
      rw [(passesLengths_iff ..).mp hp]
      exact diagonal_row_width b s select _ r diag
    rw [d0,diagonal_row_selectors _ _ _ _ _ _ _ diag,Nat.zero_add]
  · intro p
    exact Nat.add_comm ..

/-- All groups together charge the original padded width at most twice. -/
theorem sum_groupRaw_le (S : ℕ) (i : Fin (n+1)) :
    (∑ s : Fin d, groupRaw S i s) ≤ 2*(S*(d^(n+1))^2) := by
  cases d with
  | zero => simp
  | succ k =>
    apply Nat.le_of_mul_le_mul_right (c := k+1)
    · rw [Finset.sum_mul]
      have bound := Finset.sum_le_sum (s := Finset.univ) (fun j _ => groupRaw_le S i (j : Fin (k+1)))
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm (k+1)] using bound
    · omega

/-- In native units, the total joint weight is bounded by twice the selected
communication, the actual total incoming data, and twice the original raw width.
This is the combinatorial bound on page 30 before applying the numerical scales. -/
theorem total_groupWords_le {A : Type*} [Fintype A] (recv : A → Label (n+1) d) (width : A → ℕ)
    (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (hp : passesLengths b s select D) :
    (∑ j : Fin d, groupWords recv width blocks K h b D j) ≤
      1000000*(2*(cutWidth b s select (chosen b s select) +
        Fintype.card (Packet n d blocks)*VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h) +
        ∑ a, width a) + 2*(blocks*(h*b)*(d^(n+1))^2) := by
  simp only [groupWords,dite_eq_left (Fin.isLt _),TeamNative.scaledWeight,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  change 1000000*((∑ j : Fin d, incident blocks K h D j) + ∑ j : Fin d, dataAt recv width D.1 j) +
    (∑ j : Fin d, groupRaw (blocks*(h*b)) D.1 j) ≤ _
  rw [sum_incident,sum_reserved b s select D hp,sum_dataAt]
  exact Nat.add_le_add_left (sum_groupRaw_le _ _) _

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelDirectoryTicks

/-! # Sparse end-to-end cost of constructing and traversing the label directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial Finset
open scoped BigOperators

/-- Adding a live oriented cable increases the degree only at its two endpoints. -/
theorem Cable.prepend_length (e : Cable) (c : ℕ) (xs : List Incident) :
    (e.prepend c xs).length ≤ xs.length + (if c=e.src then 1 else 0) + (if c=e.dst then 1 else 0) := by
  unfold Cable.prepend
  split_ifs <;> (try simp only [List.length_cons]) <;> omega

/-- The total number of linked visits across the cells is at most twice the number
of physical cable descriptors, even with parallel cables and absorbed rows. -/
theorem incidence_count_le (rows : ℕ → Cable) (cells n : ℕ) :
    (∑ c ∈ range cells, (incidents rows c n).length) ≤ 2*n := by
  induction n with
  | zero => simp [incidents]
  | succ i ih =>
    have h := sum_le_sum (s := range cells) (fun c _ => (rows i).prepend_length c (incidents rows c i))
    change (∑ c ∈ range cells, ((rows i).prepend c (incidents rows c i)).length) ≤ _
    apply h.trans
    rw [sum_add_distrib,sum_add_distrib]
    simp only [sum_ite_eq',Finset.mem_range]
    split_ifs <;> omega

/-- Total cost of the fixed initializer followed by all candidate and commit passes. -/
def directoryTicks (l : Layout) (z : ℕ) (m : ℕ → ℕ) :=
  initTicks l + assignmentTicks RoutingISA.LabelTrial.setup.slots z l.cells
    (fun c => (directoryRows l m c).length)

/-- The complete machine is linear in the actual cell and descriptor counts and
uses a cubic factor in the number of labels. -/
theorem directoryTicks_le (l : Layout) (m : ℕ → ℕ) (z : ℕ) (hz : l.labels = z+1) :
    directoryTicks l z m ≤ 600*(1+l.cells+l.cableCount+l.deliveryCount)*(l.labels+1)^3 := by
  let n := 1+l.cells+l.cableCount+l.deliveryCount
  let k := (l.labels+1)^3
  have pos : 0 < n := by dsimp [n]; omega
  have one : 0 < k := by dsimp [k]; positivity
  have sq : l.labels^2 ≤ k := by
    dsimp [k]
    nlinarith only [Nat.zero_le (l.labels^3), Nat.zero_le (l.labels^2), Nat.zero_le l.labels]
  have count : (∑ c ∈ range l.cells, (directoryRows l m c).length) ≤ 2*l.cableCount :=
    incidence_count_le _ _ _
  have scan := assignmentTicks_le (setupSlots := RoutingISA.LabelTrial.setup.slots) (by decide) z l.cells
    (fun c => (directoryRows l m c).length)
  rw [← hz] at scan
  have nn := Nat.le_mul_of_pos_right n one
  have kk := Nat.le_mul_of_pos_left k pos
  have init := initTicks_le l
  have a : initTicks l ≤ 126*(n*k) := by have hn : n = 1+l.cells+l.cableCount+l.deliveryCount := rfl; omega
  have c : 1+l.cells+(∑ i ∈ range l.cells, (directoryRows l m i).length) ≤ 2*n := by dsimp [n]; omega
  have b := (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 200 c))
  change directoryTicks l z m ≤ 600*n*k
  unfold directoryTicks
  calc
    _ ≤ 126*(n*k)+(200*(2*n))*k := Nat.add_le_add a (scan.trans b)
    _ = 526*(n*k) := by ring
    _ ≤ 600*n*k := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)

/-- The physical rate obeys the manuscript's scan envelope for sparse descriptor counts. -/
theorem directoryTicks_le_envelope (l : Layout) (m : ℕ → ℕ) (z B degree : ℕ) (hz : l.labels = z+1)
    (counts : 1+l.cells+l.cableCount+l.deliveryCount ≤ B*(l.cells+1)*(degree+1)) :
    directoryTicks l z m ≤ MeanChoice.scanEnvelope (600*B) l.cells degree l.labels := by
  apply (directoryTicks_le l m z hz).trans
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left 600 counts)
    (Nat.pow_le_pow_right (show 0 < l.labels+1 by omega) (show 3 ≤ 6 by decide))
  simpa only [MeanChoice.scanEnvelope,Nat.mul_assoc] using h

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelStageCache

/-! # Cache and chosen labels after each physical stage

Initialization establishes the empty conditioned means. At a fresh cell the read-only trial
computes its semantic score, and committing its least minimizer replaces every affected mean.
The label word is written after this commit, leaving the linked rows and all preceding labels
intact.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube Cube.MeanChoice Cube.LabelIndex Finset

/-- Memory readback for the assigned prefix and the current conditional means. -/
structure StageView (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before) (labelBase z k : ℕ)
    (initial current : ℕ → ℕ) : Prop where
  /-- Every label word below the native cursor is the corresponding selected label. -/
  labels : ∀ c : Fin l.cells, c.val < k → current (labelBase+c.val) = (stage (fromTables l before ep) z k c).val
  /-- Every cache word is the scaled conditional mean on exactly that prefix of cells. -/
  means : ∀ j, current ((l.trialFrame labelBase).cacheAddr (binOrdinal z j).val) =
    cache (fromTables l before ep) (cellsBefore l.cells k) (stage (fromTables l before ep) z k) j
  /-- Heads, linked rows, and per-cell demands retain their initialized values. -/
  inputs : ∀ a, l.heads ≤ a → a < l.cableMean → current a = initial a

private theorem first_stage {l : Layout} {before : ℕ → ℕ} (ep : Endpoints l before)
    (a : Acc) (view : View l before a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels)
    (labelBase z : ℕ) (hz : l.labels = z+1) : StageView l before ep labelBase z 0 a.mem a.mem := by
  constructor
  · intro c hc; omega
  · have empty : cellsBefore l.cells 0 = ∅ := by simp [cellsBefore]
    intro j
    rw [empty]
    rcases j with ⟨u,t⟩|u
    · obtain ⟨hi,_,_⟩ := binOrdinal_cable_decode u t
      rw [empty_cable_cache]
      change a.mem (if _ < l.labels^2 then l.cableMean+_ else l.dataMean+_) = _
      rw [hz,ite_eq_left hi]
      exact (view.pairs _ (by simpa [hz,pow_two] using hi)).trans view.cableTotal
    · obtain ⟨hi,hu⟩ := binOrdinal_data_decode u
      rw [empty_data_cache]
      change a.mem (if _ < l.labels^2 then l.cableMean+_ else l.dataMean+_) = _
      simp only [Layout.trialFrame,hz,not_lt.mpr hi,ite_false,hu]
      rw [view.bins u.val (by rw [hz]; exact u.isLt),view.dataTotal,hz]
  · exact fun _ _ _ => rfl

/-- The full prefix of the physical scoring and commit table agrees with the ascending
semantic minimizer after every stage, on both the chosen labels and the scaled mean cache. -/
theorem stage_cache (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before) (al : Allocated l)
    (a : Acc) (view : View l before a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels)
    (labelBase z : ℕ) (hz : l.labels = z+1) (separate : labelBase+l.cells ≤ l.heads)
    (k : ℕ) (hk : k ≤ l.cells) :
    StageView l before ep labelBase z k a.mem ((l.trialFrame labelBase).prefix z
      (fun c => incidents (cableAt l before) c l.cableCount) a.mem k) := by
  let p := l.trialFrame labelBase
  let es := fun c => incidents (cableAt l before) c l.cableCount
  let rows := fromTables l before ep
  have seg : p.cables+p.Z^2 ≤ p.data := by simpa only [p,Layout.trialFrame,pow_two] using al.cableMean
  induction k with
  | zero => exact first_stage ep a view labelBase z hz
  | succ k ih =>
    have ok : k < l.cells := hk
    let c : Fin l.cells := ⟨k,ok⟩
    let old := p.prefix z es a.mem k
    let s := cellsBefore l.cells k
    let x := stage rows z k
    let v := firstMinimum (scoreNat rows s x c)
    let pass := p.bins c.val v.val old (es k)
    let mid := pass.image old (p.Z^2+p.Z)
    have oldView : StageView l before ep labelBase z k a.mem old := ih ok.le
    have prior (o : Fin l.cells) : o ∈ s ↔ o < c := by simp [s,cellsBefore,Fin.lt_def,c]
    have read (o : Fin l.cells) (h : o < c) : old (p.labels+o.val) = (x o).val := oldView.labels o h
    have he := al.heads
    have hn := al.nodes
    have hd := al.data
    have demand : old (p.demands+c.val) = sumWidth
        (fun i => if (deliveryAt l before i).1 = c.val then (deliveryAt l before i).2 else 0) l.deliveryCount :=
      (oldView.inputs _ (by change l.heads ≤ l.data+k; omega) (by change l.data+k < l.cableMean; omega)).trans
        (view.data k ok)
    have chosen : p.winner z k old (es k) = v := congrArg firstMinimum (funext fun u =>
      p.score_tables l before ep old c s x u hz prior read demand oldView.means)
    have incident (j) := p.incident_tables l before ep old c s x v hz prior read demand j
    have off (addr : ℕ) (h : addr < l.cableMean) : mid addr = old addr := by
      apply pass.image_off
      intro j _ eq
      have low := p.cacheAddr_lower seg j
      change p.cables ≤ p.cacheAddr j at low
      change addr = p.cacheAddr j at eq
      change addr < p.cables at h; omega
    have writes : p.prefix z es a.mem (k+1) = Function.update mid (labelBase+k) v.val := by
      change Function.update (p.updated z k old (es k)) (labelBase+k) (p.winner z k old (es k)).val = _
      rw [Frame.updated,chosen]
    have semantic : stage rows z (k+1) = Function.update x c v := by rw [stage,dite_eq_left ok]
    have fixed : cellsBefore l.cells (k+1) = insert c s := cellsBefore_succ ok
    change StageView l before ep labelBase z (k+1) a.mem (p.prefix z es a.mem (k+1))
    rw [writes]
    constructor
    · intro o h
      change Function.update mid (labelBase+k) v.val (labelBase+o.val) = (stage rows z (k+1) o).val
      rw [semantic]
      by_cases same : o = c
      · subst o; simp [c]
      · have hn : o.val ≠ k := fun hv => same (Fin.ext hv)
        rw [Function.update_of_ne (show labelBase+o.val ≠ labelBase+k by omega),Function.update_of_ne same,
          off _ (by omega)]
        exact oldView.labels o (by omega)
    · intro j
      change Function.update mid (labelBase+k) v.val (p.cacheAddr (binOrdinal z j).val) =
        cache rows (cellsBefore l.cells (k+1)) (stage rows z (k+1)) j
      have low := p.cacheAddr_lower seg (binOrdinal z j).val
      change l.cableMean ≤ _ at low
      rw [Function.update_of_ne (show p.cacheAddr (binOrdinal z j).val ≠ labelBase+k by omega),semantic,fixed]
      change pass.image old (p.Z^2+p.Z) (pass.addr (binOrdinal z j).val) = _
      rw [show p.Z = z+1 from hz]
      exact commit_image_cache rows s x c v pass old oldView.means
        (fun b => congrArg Prod.fst (incident b)) (fun b => congrArg Prod.snd (incident b))
        (fun _ _ eq => p.cacheAddr_injective seg eq) j
    · intro addr h₁ h₂
      rw [Function.update_of_ne (show addr ≠ labelBase+k by omega),off addr h₂]
      exact oldView.inputs addr h₁ h₂

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.LabelIndexChooserFit

/-! # Fit of the complete label program on the indexed traffic table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial MeanChoice

/-- At each trial the old cache and both incident subtotals are the scaled means for
the original traffic table. The pinned set and label map can vary with the cell. -/
def IndexedBinMeans (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m)
    (lab z : ℕ) (initial : ℕ → ℕ) : Prop :=
  ∀ (c : Fin l.cells) (v : Fin (z+1)),
    let p := l.trialFrame lab
    let rows := fun j => incidents (cableAt l m) j l.cableCount
    let t := p.prefix z rows initial c.val
    let b := p.bins c.val v.val t (rows c.val)
    let traffic := fromTables l m ep
    ∃ (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)),
      (∀ j, t (b.addr (binOrdinal z j).val) = cache traffic s x j) ∧
      (∀ j, b.before (binOrdinal z j).val = incidentSum traffic c s x j) ∧
      (∀ j, b.after (binOrdinal z j).val =
        incidentSum traffic c (insert c s) (Function.update x c v) j)

/-- All native cell and bin passes fit the allocated address space and selected word
width. The hypotheses bound only the public layout, raw volumes and mathematical means. -/
theorem indexed_frame_fitted {l : Layout} {m : ℕ → ℕ} {a : Acc}
    (view : View l m a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels)
    (al : Allocated l) (ep : Endpoints l m) {lab w z : ℕ} (placement : LabelSegment l lab)
    (space : ChooserSpace l m lab w) (hz : l.labels = z+1)
    (count : l.labels^2+l.labels < 2^w)
    (cacheCap : totalWidth (fromTables l m ep)*(z+1)^2 < 2^w)
    (scoreCap : 2*(z+1)^6*(totalWidth (fromTables l m ep))^2 < 2^w)
    (model : IndexedBinMeans l m ep lab z a.mem) :
    (l.trialFrame lab).Fitted w z (fun j => incidents (cableAt l m) j l.cableCount) a.mem := by
  let p := l.trialFrame lab
  let rows j := incidents (cableAt l m) j l.cableCount
  have labels := space.labelAddr
  have sep : p.cables+p.Z^2 ≤ p.data := by simpa only [p,Layout.trialFrame,pow_two] using al.cableMean
  have both (c : Fin l.cells) (v : Fin (z+1)) (change : Bool) :
      PassRoom p w c.val v.val (p.prefix z rows a.mem c.val) (rows c.val) change := by
    have src (i : ℕ) (hi : i < p.Z^2+p.Z) :=
      indexed_pass_space view al ep placement space z c.val v.val i change
        (hz ▸ Nat.zero_lt_succ _) c.isLt hi
    refine ⟨fun i hi => (src i hi).1,fun i hi => (src i hi).2,?_⟩
    intro i hi
    let t := p.prefix z rows a.mem c.val
    let b := p.bins c.val v.val t (rows c.val)
    obtain ⟨s,x,means,old,new⟩ := model c v
    have small : i < (z+1)^2+(z+1) := by simpa only [p,Layout.trialFrame,hz] using hi
    cases change
    · exact trial_fits (fromTables l m ep) s x c v b t means new 0
        (by simpa only [Nat.zero_add] using scoreCap) i small
    · exact commit_fits (fromTables l m ep) s x c v b t means old new cacheCap i 0 small
        fun j hj eq => (Nat.ne_of_gt hj) (p.cacheAddr_injective sep eq)
  refine ⟨hz,count,fun c hc => ?_,fun _ hc _ hi => placement.off_cache al hc hi,?_,?_⟩
  · change lab+c < 2^w
    change c < l.cells at hc
    omega
  · intro c hc v
    exact both ⟨c,hc⟩ v false
  · intro c hc
    exact both ⟨c,hc⟩ (p.winner z c (p.prefix z rows a.mem c) (rows c)) true

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelResources

/-! # A common word envelope for initialization and all public label trials -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial Cube.MeanChoice TeamScales Filter

/-- Aggregate compressed widths before self-cables are absorbed. -/
def inputWidth (l : Layout) (m : ℕ → ℕ) := sumWidth (Cable.width ∘ cableAt l m) l.cableCount +
  sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount

/-- Dropping absorbed self-cables only decreases the volume used by the chooser. -/
theorem totalWidth_le_inputWidth (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) :
    totalWidth (fromTables l m ep) ≤ inputWidth l m := by
  rw [totalWidth_tables]
  exact Nat.add_le_add_right (sumWidth_le le_rfl fun _ _ => by
    simp only [Function.comp_apply, liveWidth]; split <;> omega) _

/-- A single polynomial bound covers the number of bins, each incident sum, and
the entire accumulated trial score, also for empty source arrays. -/
def wordEnvelope (Z volume : ℕ) := 4*(volume+1)^2*(Z+1)^6

/-- Numerical capacities required by the row and cache proof. -/
theorem wordCaps (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (w : ℕ)
    (cap : wordEnvelope l.labels (inputWidth l m) < 2^w) :
    l.labels^2+l.labels < 2^w ∧
    sumWidth (Cable.width ∘ cableAt l m) l.cableCount*l.labels^2 < 2^w ∧
    sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount*l.labels^2 < 2^w ∧
    totalWidth (fromTables l m ep)*l.labels^2 < 2^w ∧
    2*l.labels^6*(totalWidth (fromTables l m ep))^2 < 2^w := by
  let D := inputWidth l m
  let Z := l.labels
  have hz : Z^2 ≤ (Z+1)^6 := (Nat.pow_le_pow_left (Nat.le_succ Z) 2).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  have hd : D ≤ (D+1)^2 := (Nat.le_succ D).trans (Nat.le_self_pow (by decide) _)
  have hC : sumWidth (Cable.width ∘ cableAt l m) l.cableCount ≤ D := Nat.le_add_right ..
  have hD : sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount ≤ D := Nat.le_add_left ..
  have hL : totalWidth (fromTables l m ep) ≤ D := totalWidth_le_inputWidth l m ep
  have hscaled : D*Z^2 < 2^w := calc
    _ ≤ (D+1)^2*(Z+1)^6 := Nat.mul_le_mul hd hz
    _ ≤ 4*(D+1)^2*(Z+1)^6 := by gcongr; exact Nat.le_mul_of_pos_left _ (by decide)
    _ < _ := cap
  refine ⟨?_,(Nat.mul_le_mul_right _ hC).trans_lt hscaled,
    (Nat.mul_le_mul_right _ hD).trans_lt hscaled,(Nat.mul_le_mul_right _ hL).trans_lt hscaled,?_⟩
  · have base : Z^2+Z ≤ (Z+1)^2 := by nlinarith
    have hs : (Z+1)^2 ≤ (Z+1)^6 := Nat.pow_le_pow_right (by omega) (by decide)
    exact ((base.trans hs).trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 4*(D+1)^2))).trans_lt cap
  · have bound : 2*Z^6*(totalWidth (fromTables l m ep))^2 ≤ 4*(D+1)^2*(Z+1)^6 := calc
      _ ≤ 4*(Z+1)^6*(D+1)^2 := by gcongr <;> omega
      _ = _ := by ring
    exact bound.trans_lt cap

/-- The common envelope also covers the constructor's raw, unscaled and
single-label-scaled input volumes. -/
theorem Fits.of_envelope (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (w : ℕ)
    (hz : 0 < l.labels) (addresses : l.dataMean+l.labels ≤ 2^w)
    (cap : wordEnvelope l.labels (inputWidth l m) < 2^w) : Fits l w m := by
  obtain ⟨_,cab,dat,_,_⟩ := wordCaps l m ep w cap
  have pos : 0 < l.labels^2 := pow_pos hz 2
  refine ⟨addresses,(Nat.le_mul_of_pos_right _ pos).trans_lt cab,
    (Nat.le_mul_of_pos_right _ pos).trans_lt dat,?_⟩
  exact (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)).trans_lt dat

/-- For the paper's alphabet and traffic volume, the complete word envelope and all
polynomial base addresses fit one team word, uniformly in the number of processors. -/
theorem eventually_envelope {α ξ : ℝ} (hα : 0 < α) (a : ℕ) (small : α*a < 1/10^6)
    (hξ : 0 ≤ ξ) (B d : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ r R w base volume : ℕ, 1 ≤ r → R ≤ n →
    logWidth r n^2 ≤ w → base ≤ (2*n*r)^d → volume ≤ B*(exterior ξ r n*R+1) →
    base + wordEnvelope (labelCount α a n) volume < 2^w := by
  filter_upwards [eventually_label_word hα a small hξ (4*(B+1)^2) d] with n bound
  intro r R w base volume hr hR hw hb hv
  let W := exterior ξ r n * R
  have hvol : volume+1 ≤ (B+1)*(W+1) := by change volume ≤ B*(W+1) at hv; rw [Nat.add_mul]; omega
  apply lt_of_le_of_lt _ (bound r R w base hr hR hw hb)
  apply Nat.add_le_add_left
  unfold wordEnvelope
  rw [show 4*(B+1)^2*(W+1)^2 = 4*((B+1)*(W+1))^2 by ring]
  gcongr

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end
