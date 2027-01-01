module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0216
public import OAI.Computability.BorderVNP.PlaneProof.S0166
public import OAI.Computability.BorderVNP.PlaneProof.S0184
public import OAI.Computability.BorderVNP.PlaneProof.S0202
public import OAI.Computability.BorderVNP.PlaneProof.S0217
public import OAI.Computability.BorderVNP.PlaneProof.S0168
public import OAI.Computability.BorderVNP.PlaneProof.S0165
public import OAI.Computability.BorderVNP.PlaneProof.S0084
public import OAI.Computability.BorderVNP.PlaneProof.S0167
public import OAI.Computability.BorderVNP.PlaneProof.S0183
public import OAI.Computability.BorderVNP.PlaneProof.S0157
public import OAI.Computability.BorderVNP.PlaneProof.S0148

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TransmissionHistoryReadback

/-! # The values seen by the cells after transmission

The scheduler correspondence associates each returning history with its unique
permitted local word. A remote delivery compares the source in the sender's prefix
memory with the physically routed link word. A remote shared interval has two
receiving endpoints. A co-located interval makes one guess for both writes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

/-- The inputs, native return and corresponding finite local choice word on one team.
The readback rules for two teams can thus use distinct memories and actual registers. -/
structure TeamHistory (w : ℕ) where
  /-- The directory popped by this team. -/
  rows : ℕ → Range w
  /-- Native public arguments. -/
  pub : Arg → Word w
  /-- Private routines of the surrounding processor. -/
  macros : TeamOpcode.Macros w 8
  /-- Memory at the start of transmission. -/
  initial : Memory w
  /-- Initial native registers. -/
  start : Bank w
  /-- The concrete returning trace, register bank and final memory. -/
  history : TableReturn pub macros start initial
  /-- The locally guessed word recovered from the return. -/
  word : SenderWords rows pub initial
  /-- The word is the return's actual chronological stream of guesses. -/
  stream : history.val.1.flatMap TeamRAM.Event.choices = List.ofFn word.val
  /-- The final memory is the checked directory fold. -/
  output : history.val.2.2 = tableMemory rows (directoryFrame pub initial 0) pub initial
    (decodeChoices rows (directoryFrame pub initial 0) (List.ofFn word.val)) (directoryFrame pub initial 13).val

namespace TeamHistory

variable {w : ℕ}

/-- Associate any native return with its word, using the checked scheduled equivalence
and its effect equations. In particular the equivalence may be the one supplied by
`image_sender_equiv` on the actual scheduler output. -/
def ofEquiv (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (E : SenderWords rows pub m ≃ TableReturn pub macros s m)
    (effects : ∀ b, (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val ∧
      (E b).val.2.2 = tableMemory rows (directoryFrame pub m 0) pub m
        (decodeChoices rows (directoryFrame pub m 0) (List.ofFn b.val)) (directoryFrame pub m 13).val)
    (z : TableReturn pub macros s m) : TeamHistory w where
  rows := rows
  pub := pub
  macros := macros
  initial := m
  start := s
  history := z
  word := E.symm z
  stream := by simpa using (effects (E.symm z)).1
  output := by simpa using (effects (E.symm z)).2

/-- The executing team as loaded from the physical frame. -/
abbrev team (h : TeamHistory w) := directoryFrame h.pub h.initial 0

/-- Number of rows the native loop actually scans. -/
abbrev count (h : TeamHistory w) := (directoryFrame h.pub h.initial 13).val

/-- Row and slot-indexed bits of the finite locally shared assignment. -/
abbrev bits (h : TeamHistory w) := decodeChoices h.rows h.team (List.ofFn h.word.val)

/-- Physical memory on entry to the indicated range. -/
abbrev before (h : TeamHistory w) (i : ℕ) := tableMemory h.rows h.team h.pub h.initial h.bits i

/-- The endpoint word at an actual bit-handling load, using the prefix memory after
all earlier rows and all earlier offsets of the current range. -/
def linkWord (h : TeamHistory w) (i : ℕ) (mode : Role) (peer : Reg) (j : ℕ) : Word w :=
  let mem := bitMemory h.rows h.team h.pub h.initial h.bits i mode j
  mem (endpointNat peer h.pub ((h.rows i).bitBank h.team j) mem)

/-- Read a consumer input in the actual final memory at its last addressed write. -/
theorem readback (h : TeamHistory w) {i mode j a}
    (write : LastWrite h.rows h.team h.count i mode j a) :
    h.history.val.2.2 a = mode.payload h.pub ((h.rows i).bitBank h.team j)
      (bitMemory h.rows h.team h.pub h.initial h.bits i mode j) (h.bits i j) := by
  rw [h.output]
  exact write.readback h.pub h.initial h.bits

/-- Local data delivery copies its live source directly to the final consumer slot. -/
theorem local_data (h : TeamHistory w) {i j a}
    (write : LastWrite h.rows h.team h.count i .dataHere j a) :
    let mem := bitMemory h.rows h.team h.pub h.initial h.bits i .dataHere j
    h.history.val.2.2 a = mem ((h.rows i).source + Fin.ofNat _ j).val :=
  h.readback write

/-- Both consumers of a co-located shared wire receive the one guessed bit at its
offset. The two destination addresses may coincide. -/
theorem local_shared (h : TeamHistory w) {i j a b}
    (left : LastWrite h.rows h.team h.count i .sharedHere j a)
    (right : LastWrite h.rows h.team h.count i .sharedHere j b) :
    h.history.val.2.2 a = (if h.bits i j then 1 else 0) ∧
      h.history.val.2.2 b = (if h.bits i j then 1 else 0) :=
  ⟨h.readback left, h.readback right⟩

/-- For a remote data row, the physical comparison on the sender forces equality
with its prescribed source. Equality of the two relay endpoints transfers the value
to the receiving cell's actual final slot. -/
theorem remote_data (sender receiver : TeamHistory w) {i j dst}
    (senderRow : i < sender.count) (senderBit : j < (sender.rows i).width.val)
    (sending : (sender.rows i).selected sender.team = some (some .sendData))
    (received : LastWrite receiver.rows receiver.team receiver.count i .receiveB j dst)
    (wire : sender.before i ((sender.rows i).senderAddress sender.pub (sender.before i) j) =
      receiver.linkWord i .receiveB 9 j) :
    receiver.history.val.2.2 dst = sender.before i ((sender.rows i).source.val+j) := by
  have check := sender.word.property i senderRow sending j senderBit
  calc
    _ = receiver.linkWord i .receiveB 9 j := receiver.readback received
    _ = _ := wire.symm.trans check.symm

/-- The two remote receiving cells of a shared wire read equal final inputs
when their true physical link words agree. -/
theorem remote_shared (left right : TeamHistory w) {i j a b}
    (toA : LastWrite left.rows left.team left.count i .receiveA j a)
    (toB : LastWrite right.rows right.team right.count i .receiveB j b)
    (wire : left.linkWord i .receiveA 10 j = right.linkWord i .receiveB 9 j) :
    left.history.val.2.2 a = right.history.val.2.2 b :=
  (left.readback toA).trans (wire.trans (right.readback toB).symm)

end TeamHistory
end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeHostScatterVisit

/-! # Visiting both physical endpoints of one crossing cable in public row order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Both physical endpoint visits, followed by advancing the public cable cursor. -/
def rowStep : Code := .seq (visit false) (.seq (visit true) (.binary .add 13 13 1))

/-- Fixed metadata budget of a two-sided row visit. -/
def rowOverhead := visitOverhead false + visitOverhead true + 1

/-- Upper clock for a single cable, charging a bit copy only at its owned live endpoints. -/
def rowTicks (l : Layout) (m : ℕ → ℕ) (i : ℕ) :=
  rowOverhead + (l.bits m i false + l.bits m i true)*(scatterStep.slots+1)

/-- Execute both ends of one real cable. All setup registers and future input words survive;
only the cable's actual external intervals on this team receive their decoded source bits. -/
theorem run_rowStep {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count)
    (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i)
    (frozen : l.Frozen before (readings m)) :
    BoundedRun pub macros rowStep s m (rowTicks l before i) (fun z => l.Ready z ∧ z.reg 13 = i+1 ∧
      z.mem = l.copyEnd before (l.copyEnd before (readings m) i false) i true) := by
  let result := l.copyEnd before (l.copyEnd before (readings m) i false) i true
  have end1 := run_visit pub macros l before fit hi false s m ready idx frozen
  have both := end1.seq (b := .seq (visit true) (.binary .add 13 13 1))
    (t := visitOverhead true+l.bits before i true*(scatterStep.slots+1)+1)
    (Q := fun z => l.Ready z ∧ z.reg 13 = i+1 ∧ z.mem = result) (fun u mu h1 => by
      have hm : readings mu = l.copyEnd before (readings m) i false := h1.2.2
      have fr := frozen.copyEnd fit hi false
      apply (run_visit pub macros l before fit hi true u mu h1.1 h1.2.1 (hm.symm ▸ fr)).seq
      intro v mv h2
      have r1 : (v 1).val = 1 := h2.1 1 (by decide)
      have r13 : (v 13).val = i := h2.2.1
      have inc : i+1 < 2^w := by have := fit.countFit; omega
      have c := (Code.binary .add 13 13 1).runFixed pub macros v mv (by
        simpa only [Code.fixedSafe,Code.safeReadOnly,NatState.ofWords,readings,r1,r13,addressOpFits] using inc)
      apply c.mono le_rfl
      rintro _ rfl
      refine ⟨?_,?_,?_⟩
      · intro j hj
        have hj' : j ≠ 13 := by intro he; subst j; norm_num at hj
        simpa only [Code.fixedEval,Code.evalNat,Function.update_of_ne hj'] using h2.1 j hj
      · simp (config := {decide := true}) [Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,readings,r13,r1]
      · exact h2.2.2.trans (congrArg (fun mem => l.copyEnd before mem i true) hm))
  apply both.mono _ fun _ => id
  dsimp [rowTicks,rowOverhead]
  rw [Nat.add_mul]
  omega

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeGroupWeightPhysicalSchedule

/-! # Physical communication loads of the native team schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical

variable {l : Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
variable {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
variable {recv : A → Fin l.cells} {w : A → ℕ}

/-- Rational joint cost of a symbol, using its actual incident shared lists,
incoming deliveries and original padded wire slots. -/
def jointCost (blocks b K h : ℕ) (D : LengthDeclaration n l.groups)
    (label : Fin l.cells → Label (n+1) l.groups) (recv : A → Fin l.cells) (w : A → ℕ) (s : Fin l.groups) : ℚ :=
  (incidentWidth blocks K h D s : ℚ) + (incomingWidth label recv w D.1 s : ℚ) +
    (groupRaw (blocks*(h*b)) D.1 s : ℚ)/1000000

/-- The group-weight word is an exact representation of its physical cost. -/
theorem ScheduleResult.weight_physical (result : ScheduleResult l teams orig mem)
    (image : PhysicalImage l orig blocks b K h D label recv w) (s : Fin l.groups) :
    TeamNative.unscale (mem (l.weights+s.val)) = jointCost blocks b K h D label recv w s := by
  rw [result.weights s.val s.isLt, image.weight_eq, TeamNative.unscale_scaledWeight]
  rfl

private theorem range_sum (f : ℕ → ℚ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ,Finset.sum_range_succ,ih]

/-- The rational weight held by an actual physical team is bounded by the mean
plus the maximal physical symbol weight. -/
theorem ScheduleResult.team_physical_le (result : ScheduleResult l teams orig mem)
    (image : PhysicalImage l orig blocks b K h D label recv w) (M : ℚ) (hM : 0 ≤ M)
    (hgroup : ∀ s, jointCost blocks b K h D label recv w s ≤ M) (j : Fin (teams.r+1)) :
    TeamNative.unscale (mem (teams.totals+j.val)) ≤
      (∑ s, jointCost blocks b K h D label recv w s)/(teams.r+1) + M := by
  let f (k : ℕ) := TeamNative.unscale (l.weight orig k)
  have fe (s : Fin l.groups) : f s.val = jointCost blocks b K h D label recv w s := by
    simp only [f,image.weight_eq,TeamNative.unscale_scaledWeight,jointCost]
  have sum : ((List.range l.groups).map f).sum = ∑ s, jointCost blocks b K h D label recv w s := by
    rw [range_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun s _ => fe s
  rw [result.totals,congrFun (TeamNative.loads_unscale teams.r (l.weight orig) l.groups) j,← sum]
  apply assigned_weight_le _ M hM
  intro t ht
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
  exact ⟨by unfold TeamNative.unscale; positivity,
    (fe ⟨k,List.mem_range.mp hk⟩).trans_le (hgroup _)⟩

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionJointHeader

/-! # The copied public branch, auxiliary and tally fields on the native evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA DiagonalResidueRAM

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- Recover the actual bit words at the destination of the native common-prefix read. -/
theorem flatAt_of_values (hw : 0 < w) (m : Memory w) (dst : ℕ) (bits : List Bool)
    (values : ∀ i : Fin bits.length, readings m (dst+i.val) = bits[i.val].toNat) : FlatAt m dst bits := by
  intro i
  apply Fin.ext
  rw [word_val _ _ ((Bool.toNat_lt _).trans_le (Nat.one_lt_pow hw.ne' (by decide)))]
  exact values i

/-- Starting from the real processor input and a populated scalar frame, the
evaluation header is read from the physical exterior blocks. Its mode, auxiliary
and subtotal fields occupy separate fixed offsets in the native copy. -/
theorem evaluation_copy {h labels : ℕ} (L : WireLayout (R+1) r link) (G : Wiring R r t d link inner n Edge)
    (u : Fin (R+1)) (pin : Fin d → Bool) (aux : List Bool) (b extra : ℕ)
    (claims : Fin (R+1) → Fin (h+labels) → ℕ)
    (length : 1+aux.length+(R+1)*(h+labels)*b+extra = L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool)
    (ibase hbase starbase dst : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hw : 0 < w) :
    let bits := padded (evaluation aux b claims) extra
    let fits : bits.length = L.header := by simpa [bits,padded,evaluation_length] using length
    let ext := exterior L bits fits payload
    let f := G.transferFrame u L.header dst
    (G.processorFields u pin ext ibase hbase starbase).ContainsInput m →
    f.At (readings pub) (readings m) → f.Fits w (pub 0).val →
    ∃ es q mq, Runs pub mac readBroadcast s m es q mq ∧ traceCost es ≤ f.readTicks ∧
      readings mq = f.copied (readings m) L.header ∧ FlatAt mq dst bits ∧
      mq dst = word w 1 ∧ FlatAt mq (dst+1) aux ∧
      DiagonalTallyBits.WordsAt mq (dst+1+aux.length) (DiagonalTallyRAM.broadcast b claims) := by
  intro bits fits ext f physical resident room
  obtain ⟨es,q,mq,run,cost,_,mem,vals⟩ := native_copy L G u pin ext bits fits
    (exterior_header L bits fits payload) ibase hbase starbase dst pub mac s m hw physical resident room
  have flat := flatAt_of_values hw mq dst bits vals
  have fields : FlatAt mq dst (spelling aux (DiagonalTallyRAM.broadcast b claims)) := flat.left
  have mode := fields (⟨0,by simp [spelling]⟩)
  have aux' := (FlatAt.right (xs := [true]) (ys := aux++(DiagonalTallyRAM.broadcast b claims).flatten) fields).left
  exact ⟨es,q,mq,run,cost,mem,flat,by simpa [spelling] using mode,aux',fieldsAt_padded hw dst aux _ extra flat⟩

/-- Supply all tally-stage input hypotheses from scalar layout, stored increment
records and a genuine copied evaluation header. The local scatter preserves those
raw words by the disjoint half-open ranges, giving the stage's required `bitsAt`. -/
theorem tally_input {teams h labels b : ℕ} (claims : Fin teams → Fin (h+labels) → ℕ)
    (aux : List Bool) (extra dst : ℕ) (f : DiagonalTallyRAM.Frame)
    (pub : Arg → Word w) (m : Memory w) (rs : List (ℕ × ℕ)) (hw : 0 < w)
    (copy : FlatAt m dst (padded (evaluation aux b claims) extra))
    (rawBase : f.rawBits = dst+1+aux.length) (nTeams : f.teams = teams)
    (nDim : f.dim = h+labels) (width : f.width = b)
    (fit : f.addressesFit w (pub 0).val) (resident : f.resident pub m)
    (records : DiagonalTallyScatter.RecordsAt m f.records rs) (count : rs.length = f.count)
    (coords : ∀ r ∈ rs, r.1 < f.dim)
    (valuesFit : ∀ a, (m a).val + DiagonalTallyScatter.incrementAt f.localBase a rs < 2^w)
    (recordsDisjoint : DiagonalTallyRAM.separated f.records (2*f.count) f.localBase f.dim)
    (localDir : DiagonalTallyRAM.separated f.localBase f.dim ((pub 0).val+32) 12)
    (claimDir : DiagonalTallyRAM.separated f.claims (f.teams*f.dim) ((pub 0).val+32) 12)
    (rawLocal : DiagonalTallyRAM.separated f.localBase f.dim f.rawBits ((f.teams*f.dim)*f.width))
    (rawClaim : DiagonalTallyRAM.separated f.rawBits ((f.teams*f.dim)*f.width) f.claims (f.teams*f.dim))
    (claimLocal : DiagonalTallyRAM.separated f.localBase f.dim f.claims (f.teams*f.dim))
    (claimBeforeTotal : f.claims+f.dim*f.teams ≤ f.totals) :
    DiagonalTallyRAM.Input f pub m rs (DiagonalTallyRAM.broadcast b claims) := by
  apply DiagonalTallyRAM.Input.of_disjoint f pub m rs _ fit resident records count coords valuesFit
    _ _ _ recordsDisjoint localDir claimDir rawLocal rawClaim claimLocal claimBeforeTotal
  · rw [rawBase]
    exact fieldsAt_padded hw dst aux _ extra copy
  · rw [nTeams,nDim]
    exact field_count claims b
  · rw [width]
    exact field_width claims b

/-- The all-zero branch has the same physical header capacity. Its unique exterior
also zeros every transmission and padding bit, and the copied native branch is zero. -/
theorem unit_copy (L : WireLayout (R+1) r link) (G : Wiring R r t d link inner n Edge)
    (u : Fin (R+1)) (pin : Fin d → Bool) (ibase hbase starbase dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (hw : 0 < w) :
    let bits := unit L.header
    let fits : bits.length = L.header := List.length_replicate
    let ext := exterior L bits fits (fun _ _ _ => false)
    let f := G.transferFrame u L.header dst
    (G.processorFields u pin ext ibase hbase starbase).ContainsInput m →
    f.At (readings pub) (readings m) → f.Fits w (pub 0).val →
    ∃ es q mq, Runs pub mac readBroadcast s m es q mq ∧ traceCost es ≤ f.readTicks ∧
      FlatAt mq dst bits ∧ mq dst = word w 0 := by
  intro bits fits ext f physical resident room
  obtain ⟨es,q,mq,run,cost,_,_,vals⟩ := native_copy L G u pin ext bits fits
    (exterior_header L bits fits _) ibase hbase starbase dst pub mac s m hw physical resident room
  have flat := flatAt_of_values hw mq dst bits vals
  have h : 0 < bits.length := fits ▸ room.branch
  exact ⟨es,q,mq,run,cost,flat,by simpa [bits,unit] using flat ⟨0,h⟩⟩

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamRowFold

/-! # Chronological memory and vertex-directory image of the owned row scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned VPVNP.BurstRAM

/-- The two mutable outputs threaded through the group roles. -/
structure ViewState (w : ℕ) where
  /-- Word address of the next free vertex triple. -/
  out : ℕ
  /-- The entire physical RAM image, including shared views, private stores and declarations. -/
  mem : Memory w

/-- The public symbols corresponding to a native square-table ordinal. -/
def pairAt (d : ℕ) (q : Fin (d*d)) : Fin d × Fin d := finProdFinEquiv.symm q

/-- The successive physical row images in the exact order used by the native loop. -/
def fold {w : ℕ} (l : TeamRowPrepare.Layout) (owner : Fin l.d → ℕ)
    (step : Fin l.d → Fin l.d → ViewState w → ViewState w) (start : ViewState w) :
    ℕ → ViewState w
  | 0 => start
  | q+1 =>
    let before := fold l owner step start q
    if h : q < l.d*l.d then
      let p := pairAt l.d ⟨q,h⟩
      if owner p.1 = l.teamID then step p.1 p.2 before else before
    else before

/-- One in-range row either updates the two outputs by its actual role or
retains them at the next ordinal. -/
theorem fold_succ {w : ℕ} (l : TeamRowPrepare.Layout) (owner : Fin l.d → ℕ)
    (step : Fin l.d → Fin l.d → ViewState w → ViewState w) (start : ViewState w)
    (q : ℕ) (hq : q < l.d*l.d) :
    fold l owner step start (q+1) =
      let p := pairAt l.d ⟨q,hq⟩
      let prev := fold l owner step start q
      if owner p.1 = l.teamID then step p.1 p.2 prev else prev := by
  simp only [fold,hq,dite_true]

/-- At an owned endpoint the role's exact memory transformer is applied once. -/
theorem fold_role {w : ℕ} (l : TeamRowPrepare.Layout) (owner : Fin l.d → ℕ)
    (step : Fin l.d → Fin l.d → ViewState w → ViewState w) (start : ViewState w)
    (q : ℕ) (hq : q < l.d*l.d) (own : owner (pairAt l.d ⟨q,hq⟩).1 = l.teamID) :
    fold l owner step start (q+1) =
      step (pairAt l.d ⟨q,hq⟩).1 (pairAt l.d ⟨q,hq⟩).2 (fold l owner step start q) := by
  rw [fold_succ _ _ _ _ _ hq, ite_eq_left own]

/-- A row whose first group belongs to another team leaves both outputs in place. -/
theorem fold_skip {w : ℕ} (l : TeamRowPrepare.Layout) (owner : Fin l.d → ℕ)
    (step : Fin l.d → Fin l.d → ViewState w → ViewState w) (start : ViewState w)
    (q : ℕ) (hq : q < l.d*l.d) (own : owner (pairAt l.d ⟨q,hq⟩).1 ≠ l.teamID) :
    fold l owner step start (q+1) = fold l owner step start q := by
  rw [fold_succ _ _ _ _ _ hq, ite_eq_right own]

/-- Numeric array lookup on in-range group indices; the default is never read
by the physical iterator. -/
def wordOwner {d : ℕ} (owner : Fin d → ℕ) (i : ℕ) := if h : i < d then owner ⟨i,h⟩ else 0

/-- Instantiate the native scan with the chronological row transformers. Each
owned row supplies its concrete emitted trace and resulting memory and pointer.
The final native state is the full ordered fold, including its unchanged input
words and all earlier row stores. -/
theorem scan_fold {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (strict diagonal : Code) (l : TeamRowPrepare.Layout) (owner : Fin l.d → ℕ)
    (cost : ℕ → ℕ) (bits : ℕ → List Bool) (step : Fin l.d → Fin l.d → ViewState w → ViewState w)
    (s : Bank w) (m : Memory w) (fit : l.Fits w) (hf : readings pub 0 = l.frame)
    (inventory : ∀ q, let z := fold l owner step ⟨readings s 7,m⟩ q
      l.Fields (readings z.mem) ∧ ∀ g : Fin l.d, readings z.mem (l.ownerBase+g.val) = owner g)
    (role : ∀ q : Fin (l.d*l.d), let p := pairAt l.d q
      let prev := fold l owner step ⟨readings s 7,m⟩ q.val
      let next := step p.1 p.2 prev
      owner p.1 = l.teamID → ∀ u : Bank w, readings u 7 = prev.out →
        TeamRowPrepare.ReadyRow l (readings prev.mem) q.val (.ofWords u prev.mem) →
        TraceRun pub mac (if p.1 = p.2 then diagonal else strict) u prev.mem (bits q.val) (cost q.val)
          (fun t mt => readings t 7 = next.out ∧ mt = next.mem ∧
            readings t 22 = q.val ∧ readings t 23 = l.d*l.d)) :
    let last := fold l owner step ⟨readings s 7,m⟩ (l.d*l.d)
    TraceRun pub mac (scan strict diagonal) s m (choices l (wordOwner owner) bits)
      (ticks l (wordOwner owner) cost) (fun t mt =>
        readings t 7 = last.out ∧ mt = last.mem ∧ readings t 22 = l.d*l.d ∧ readings t 23 = l.d*l.d) := by
  let initial : ViewState w := ⟨readings s 7,m⟩
  let I (q : ℕ) (u : Word w) (mu : Memory w) :=
    u.val = (fold l owner step initial q).out ∧ mu = (fold l owner step initial q).mem
  have pubWords (q : ℕ) (u : Word w) (mu : Memory w) (ih : I q u mu) :
      l.Fields (readings mu) ∧ ∀ g < l.d, readings mu (l.ownerBase+g) = wordOwner owner g := by
    rw [ih.2]
    refine ⟨(inventory q).1,fun g hg => ?_⟩
    simpa only [wordOwner,hg,dite_true] using (inventory q).2 ⟨g,hg⟩
  have ownAt (q : ℕ) (hq : q < l.d*l.d) :
      wordOwner owner (q/l.d) = owner (pairAt l.d ⟨q,hq⟩).1 := by
    have hd : q/l.d < l.d := (pairAt l.d ⟨q,hq⟩).1.isLt
    simp only [wordOwner,hd,dite_true]
    rfl
  have skip (q : ℕ) (hq : q < l.d*l.d) (ho : wordOwner owner (q/l.d) ≠ l.teamID)
      (u : Word w) (mu : Memory w) (ih : I q u mu) : I (q+1) u mu := by
    change _ = (fold l owner step initial (q+1)).out ∧ _ = (fold l owner step initial (q+1)).mem
    rw [fold_skip _ _ _ _ _ hq (ownAt q hq ▸ ho)]
    exact ih
  have visit (q : ℕ) (hq : q < l.d*l.d) (ho : wordOwner owner (q/l.d) = l.teamID)
      (u : Bank w) (mu : Memory w) (ih : I q (u 7) mu)
      (ready : TeamRowPrepare.ReadyRow l (readings mu) q (.ofWords u mu)) :
      TraceRun pub mac (if q/l.d = q%l.d then diagonal else strict) u mu (bits q) (cost q) (Next l I q) := by
    let p := pairAt l.d ⟨q,hq⟩
    have owned : owner p.1 = l.teamID := ownAt q hq ▸ ho
    have eqn : (q/l.d = q%l.d) ↔ p.1 = p.2 := by
      change p.1.val = p.2.val ↔ p.1 = p.2
      exact Fin.val_inj
    have hm := ih.2
    subst mu
    have hcode : (if q/l.d = q%l.d then diagonal else strict) =
        (if p.1 = p.2 then diagonal else strict) := by
      by_cases he : p.1 = p.2
      · simp [he,eqn.mpr he]
      · simp [he,eqn.not.mpr he]
    rw [hcode]
    apply (role ⟨q,hq⟩ owned u ih.1 ready).mono le_rfl
    rintro t mt ⟨ptr,mem,cur,bound⟩
    refine ⟨?_,cur,bound⟩
    change _ = (fold l owner step initial (q+1)).out ∧ _ = (fold l owner step initial (q+1)).mem
    rw [fold_role _ _ _ _ _ hq owned]
    exact ⟨ptr,mem⟩
  have run := scan_run pub mac strict diagonal l (wordOwner owner) cost bits I s m fit hf
    ⟨rfl,rfl⟩ pubWords skip visit
  exact run.mono le_rfl fun _ _ h => ⟨h.1.1,h.1.2,h.2⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedStop

/-! # Physical stopping cases for the trusted-clock team loop

An accepted or deferred instruction reaches its true endpoint without touching the
remaining supply. A rejected guard or bad range reaches a physical rejecting row
outside the sorter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM TeamPrivateFragment TeamSiteEvents TeamSiteChoices SupplyRun
open RAMSerialization (WordRecord)

variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}
variable (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ)
local notation "FullBank" => Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g)))

/-- The physically reached label distinguishes a good live or halted close from
a rejected instruction, even when an earlier valid private return had weight zero. -/
def outcome (last : Bool) (sg : Option Bool) (pc : Fin p) (q : Label P Q m g) : Verdict → Prop
  | .accepted => q = loopLabel last (.close sg none)
  | .handoff => q = loopLabel last (.close sg (some pc))
  | .reject => (∃ z : Endpoint.Label P Q (m+1) g, q = .site (.block z)) ∧ code P lib mark q = .halt false

private theorem noncallback (pub : Fin k → Word w) (s : TeamOpcode.State w p r) (c : Window w)
    (last : Bool) (sg : Option Bool) (ex : TeamLocalClock.Loop.Exit p r a) (q : Loop.Label P Q (m+1) g)
    (guard : exit P pub s c = ex) (terminal : ∀ out, ex ≠ .callback out)
    (row : regular P lib mark (.clock sg (.exit ex)) = .goto q)
    (base : FullBank) (suffix : List Bool) (safe : c.Safe) (clock : base ∘ loopPort ∘ Port.clock = c.bank pub s) :
    ∃ t ≤ 1050*(w+1)^2+1, StackRuns (replay (code P lib mark)) t
      (loopLabel last (.clock sg (.enter s.pc)),suffix) base (loopLabel last q,suffix) base := by
  let b := base ∘ loopPort (m:=m) (g:=g)
  obtain ⟨t,ht,run⟩ := regular_clock P lib mark sg pub s c.block c.global c.elapsed c.cap safe b clock suffix
  change StackRuns (replay (regular P lib mark)) _ _ _ (.clock sg (.exit (exit P pub s c)),suffix)
    (installStacks Port.clock b (outputBank P pub s c)) at run
  rw [guard,noncallback_bank P pub s c (fun o => guard ▸ terminal o),
    installStacks_eq (fun _ _ he => Port.clock.inj he) b _ (congrFun clock)] at run
  have go : StackRuns (replay (regular P lib mark)) 1 (.clock sg (.exit ex),suffix) b (q,suffix) b :=
    replay_segment (.cons (.goto row) (.nil ..)) suffix
  have lift := regular_lift P lib mark last base (run.trans go)
  rw [installStacks_eq loopPort_injective base b (fun _ => rfl)] at lift
  exact ⟨t+1,by omega,lift⟩

private theorem bad_callback (last : Bool) (sg : Option Bool) (pc : Fin p) (bank : PrivateRAM.LogConfig w p r)
    (out : TeamOpcode.Exit p r a) (bad : Invalid bank out) (win : Window w) (tick : Word w)
    (pub : Fin k → Word w) (rs : List (WordRecord (w+1))) (base : FullBank)
    (ready : Work.Ready hw H rs (base ∘ loopPort)) (clock : base ∘ loopPort ∘ Port.clock = win.callbackBank pub bank.reg tick)
    (suffix : List Bool) :
    ∃ t q b, t ≤ 1+TeamBurstCallback.rejectCost w ∧ StackRuns (replay (code P lib mark)) t
      (loopLabel last (.clock sg (.exit (.callback out))),suffix) base (q,suffix) b ∧ outcome P lib mark last sg pc q .reject := by
  cases bad with
  | nativeReject | nativeReturn =>
    exact ⟨2,.site (.block .invalid),base,by unfold TeamBurstCallback.rejectCost; omega,
      .cons (.goto rfl) (.cons (.goto rfl) (.nil ..)),⟨.invalid,rfl⟩,rfl⟩
  | badAddress j addr len next overflow =>
    obtain ⟨t,ht,b,run,halt⟩ := burst_reject P lib mark last sg j addr len next ready
      (bank.reg addr) (bank.reg len) tick win.cap (congrFun clock (.isa (.reg addr)))
      (congrFun clock (.isa (.reg len))) (congrFun clock .stamp) (congrFun clock .maxBurst)
      (fun h => Nat.not_le_of_lt overflow h.2) suffix
    exact ⟨t,_,b,ht,run,⟨_,rfl⟩,halt⟩

/-- The finite native supply description's terminal case always gives a real physical
terminal or the precise handoff label. The accepting and deferred cases preserve the
full caller bank. -/
theorem stop_run (pub : Fin k → Word w) (N : ℕ) (s : TeamOpcode.State w p r) (c : Window w)
    (u : Supply) (v : Verdict) (halt : SupplyRun.Run P pub (fun j => TimedSupply.shadow N (lib j)) (N+1) s c u [] s c v)
    (last : Bool) (sg : Option Bool) (rs : List (WordRecord (w+1))) (base : FullBank) (suffix : List Bool)
    (safe : c.Safe) (clock : base ∘ loopPort ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs (base ∘ loopPort)) :
    ∃ t q b, t ≤ Work.closeBudget w ∧ StackRuns (replay (code P lib mark)) t
      (loopLabel last (.clock sg (.enter s.pc)),suffix) base (q,suffix) b ∧
      outcome P lib mark last sg s.pc q v ∧ (v ≠ .reject → b = base) := by
  cases halt with
  | accept h =>
    obtain ⟨t,ht,run⟩ := noncallback P lib mark pub s c last sg _ (.close sg none) h (fun _ => by simp) rfl base suffix safe clock
    exact ⟨t,_,base,by unfold Work.closeBudget; omega,run,rfl,fun _ => rfl⟩
  | handoff h =>
    obtain ⟨t,ht,run⟩ := noncallback P lib mark pub s c last sg _ (.close sg (some s.pc)) h (fun _ => by simp) rfl base suffix safe clock
    exact ⟨t,_,base,by unfold Work.closeBudget; omega,run,rfl,fun _ => rfl⟩
  | rejectGuard h =>
    obtain ⟨t,ht,run⟩ := noncallback P lib mark pub s c last sg _ .reject h (fun _ => by simp) rfl base suffix safe clock
    have endStep : StackRuns (replay (code P lib mark)) 1 (loopLabel last .reject,suffix) base
        (.site (.block .invalid),suffix) base := .cons (.goto rfl) (.nil ..)
    exact ⟨t+1,_,base,by unfold Work.closeBudget TeamBurstCallback.rejectCost; omega,
      run.trans endStep,⟨⟨.invalid,rfl⟩,rfl⟩,fun _ => rfl⟩
  | rejectCallback admit _ reason =>
    let b := base ∘ loopPort (m:=m) (g:=g)
    let win := c.charge (opcodeBurst P s).val
    let cb := win.callbackBank pub (TeamOpcode.prepare P pub s).2.reg c.first
    let mid := installStacks Port.clock b cb
    obtain ⟨t,ht,guard⟩ := regular_clock P lib mark sg pub s c.block c.global c.elapsed c.cap safe b clock suffix
    change StackRuns (replay (regular P lib mark)) _ _ _ (.clock sg (.exit (exit P pub s c)),suffix)
      (installStacks Port.clock b (outputBank P pub s c)) at guard
    rw [admit,callback_bank P pub s c _ admit] at guard
    have lift := regular_lift P lib mark last base guard
    let full := installStacks loopPort base mid
    have back : full ∘ loopPort = mid := loop_install base mid
    have hb : (full ∘ loopPort) ∘ Port.clock = cb := by
      rw [back]; exact funext fun j => installStacks_at (fun _ _ he => Port.clock.inj he) ..
    have wr : Work.Ready hw H rs (full ∘ loopPort) := back ▸ ready.installClock cb
    obtain ⟨z,q,out,hz,path,reject⟩ := bad_callback P lib mark last sg s.pc _ _ reason win c.first pub rs full wr hb suffix
    exact ⟨t+z,q,out,by unfold Work.closeBudget; omega,lift.trans path,reject,fun h => (h rfl).elim⟩

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionDataLastWrite

/-! # Last writers of the actual placed data inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory Function

variable {w : ℕ}

/-- On the receiver, a data row selects either a local copy or a physical read
from team A. A data row never writes its nominal A destination. -/
theorem Range.receivingData (r : Range w) (hw : 0 < w) (tag : r.kind = 1) :
    r.selected r.teamB = some (some (if r.teamA = r.teamB then .dataHere else .receiveB)) := by
  have one : (1 : Word w) ≠ 0 := fun h => by
    have v := congrArg Fin.val h
    simp only [Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (Nat.one_lt_pow hw.ne' (by decide : 1 < 2))] at v
    omega
  by_cases here : r.teamA = r.teamB <;>
    simp [Range.selected,Range.bank,decision,Decision.role,tag,one,here,Ne.symm]

private theorem data_dest {r : Range w} {team : Word w} (hw : 0 < w) (tag : r.kind = 1)
    {mode : Role} (sel : r.selected team = some (some mode)) {reg : Reg}
    (dst : reg ∈ mode.destinations) : reg = 14 := by
  have one : (1 : Word w) ≠ 0 := fun h => by
    have v := congrArg Fin.val h
    simp only [Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (Nat.one_lt_pow hw.ne' (by decide : 1 < 2))] at v
    omega
  simp (config := {decide := true}) only [Range.selected,decision,Decision.role,Range.bank,tag] at sel
  split_ifs at sel <;> cases sel <;> simp_all [Role.destinations]

/-- The four transfer columns that concern a data destination. These are read from
the scheduler image by `DataWriter.range_fields`; the source columns locate
the source team and its prepared data. -/
structure DataColumns (rows : ℕ → Range w) (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → ℕ) (origin stride : ℕ) : Prop where
  /-- All entries of the data prefix have tag one. -/
  kind : ∀ i : Fin (d.directory pp lp).length, (rows i).kind = 1
  /-- Destination team is the owner of the actual cell. -/
  team : ∀ i : Fin (d.directory pp lp).length, (rows i).teamB.val = owner (d.directory pp lp)[i.val].cell
  /-- Length of the exact populated delivery piece. -/
  width : ∀ i : Fin (d.directory pp lp).length, (rows i).width.val = (d.directory pp lp)[i.val].width
  /-- Receiver location is its physical bank base plus the within-cell slot. -/
  destination : ∀ i : Fin (d.directory pp lp).length,
    (rows i).dstB.val = origin+(d.directory pp lp)[i.val].cell*stride+(d.directory pp lp)[i.val].slot

/-- In the completed data-plus-shared directory, each bit of a genuine populated
data demand is the last writer of its assigned cell input. Compaction retains the
candidate, the two slicing schemes distinguish logical lanes, and the supplied-word
allocation gives distinct absolute addresses even for two ranges on the same team. -/
theorem data_lastWrite_disjoint {rows : ℕ → Range w} {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (place : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) (fits : origin+cells*stride ≤ 2^w) {owner : ℕ → ℕ}
    (cols : DataColumns rows d pp lp owner origin stride) (count : ℕ) (enough : (d.directory pp lp).length ≤ count)
    (i : Fin (d.directory pp lp).length) (j : Fin (d.directory pp lp)[i.val].width)
    (shared : ∀ k, (d.directory pp lp).length ≤ k → k < count → ∀ m,
      (rows k).selected (rows i).teamB = some (some m) → ∀ reg ∈ m.destinations,
        (origin+cells*stride ≤ ((rows k).bank (rows i).teamB reg).val ∨
         ((rows k).bank (rows i).teamB reg).val + (rows k).width.val ≤ origin) ∧
        ((rows k).bank (rows i).teamB reg).val + (rows k).width.val ≤ 2^w) :
    LastWrite rows (rows i).teamB count i.val
      (if (rows i).teamA = (rows i).teamB then .dataHere else .receiveB) j.val
      (d.deliveredAt pp lp origin stride ⟨i,j⟩) := by
  let team := (rows i).teamB
  let mode : Role := if (rows i).teamA = team then .dataHere else .receiveB
  let a := d.deliveredAt pp lp origin stride ⟨i,j⟩
  have addr (n : Fin (d.directory pp lp).length) (k : Fin (d.directory pp lp)[n.val].width) :
      d.deliveredAt pp lp origin stride ⟨n,k⟩ = (rows n).dstB.val+k.val :=
    congrArg (· + k.val) (cols.destination n).symm
  have input_lt (n : Fin (d.directory pp lp).length) (k : Fin (d.directory pp lp)[n.val].width) :
      (rows n).dstB.val+k.val < origin+cells*stride := addr n k ▸ place.deliveredAt_lt bound origin stride room ⟨n,k⟩
  have positive (n : Fin (d.directory pp lp).length) : 0 < (d.directory pp lp)[n.val].width := by
    have mem := List.getElem_mem n.isLt
    exact of_decide_eq_true (List.mem_filter.mp (show (d.directory pp lp)[n.val] ∈ d.directory pp lp from mem)).2
  have fit (n : Fin (d.directory pp lp).length) :
      (rows n).dstB.val+(rows n).width.val ≤ 2^w := by
    let k : Fin (d.directory pp lp)[n.val].width := ⟨_,Nat.sub_lt (positive n) (by decide : 0 < 1)⟩
    have h := (input_lt n k).trans_le fits
    dsimp [k] at h
    rw [cols.width]; omega
  have selected : (rows i).selected team = some (some mode) := (rows i).receivingData hw (cols.kind i)
  apply LastWrite.of_intervals (i.isLt.trans_le enough) (show j.val < (rows i).width.val by rw [cols.width]; exact j.isLt)
    selected 14 (by dsimp [mode]; split <;> decide) (addr i j)
  · intro e he; rw [data_dest hw (cols.kind i) selected he]; exact fit i
  · intro e he; exact Or.inl (congrArg (fun x => ((rows i).bank team x).val) (data_dest hw (cols.kind i) selected he))
  · intro n hin hn m hm reg hr
    by_cases raw : n < (d.directory pp lp).length
    · let p : Fin (d.directory pp lp).length := ⟨n,raw⟩
      have hreg : reg = 14 := data_dest hw (cols.kind p) hm hr
      subst reg
      refine ⟨fit p,?_⟩
      change a < (rows p).dstB.val ∨ (rows p).dstB.val+(rows p).width.val ≤ a
      by_contra! clash
      let k : Fin (d.directory pp lp)[p.val].width := ⟨a-(rows p).dstB.val,by rw [← cols.width p]; omega⟩
      have he : d.deliveredAt pp lp origin stride ⟨i,j⟩ = d.deliveredAt pp lp origin stride ⟨p,k⟩ := by
        rw [addr p k]; change a = (rows p).dstB.val+(a-(rows p).dstB.val); omega
      have same := congrArg (fun b : d.PopulatedBit pp lp => b.1.val) (place.deliveredAt_injective bound origin stride room he)
      exact (Nat.ne_of_lt hin) same
    · obtain ⟨start,cap⟩ := shared n (by omega) hn m hm reg hr
      refine ⟨cap,start.elim (fun lo => Or.inl ((place.deliveredAt_lt bound origin stride room ⟨i,j⟩).trans_le lo)) ?_⟩
      intro hi
      have lo : origin ≤ a := by
        change origin ≤ origin + _ + _ + _
        omega
      exact Or.inr (hi.trans lo)

/-- The data-first specialization places every later writable range above the data slabs. -/
theorem data_lastWrite {rows : ℕ → Range w} {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (place : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) (fits : origin+cells*stride ≤ 2^w) {owner : ℕ → ℕ}
    (cols : DataColumns rows d pp lp owner origin stride) (count : ℕ) (enough : (d.directory pp lp).length ≤ count)
    (i : Fin (d.directory pp lp).length) (j : Fin (d.directory pp lp)[i.val].width)
    (shared : ∀ k, (d.directory pp lp).length ≤ k → k < count → ∀ m,
      (rows k).selected (rows i).teamB = some (some m) → ∀ reg ∈ m.destinations,
        origin+cells*stride ≤ ((rows k).bank (rows i).teamB reg).val ∧
        ((rows k).bank (rows i).teamB reg).val + (rows k).width.val ≤ 2^w) :
    LastWrite rows (rows i).teamB count i.val
      (if (rows i).teamA = (rows i).teamB then .dataHere else .receiveB) j.val
      (d.deliveredAt pp lp origin stride ⟨i,j⟩) := by
  apply data_lastWrite_disjoint place bound origin stride room hw fits cols count enough i j
  intro k hk hc m hm r hr
  obtain ⟨lo,fit⟩ := shared k hk hc m hm r hr
  exact ⟨Or.inl lo,fit⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionSharedLastWrite

/-! # Last writes to the two ordered banks of each shared symbol pair -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA RoutingISA.Transmission VPVNP.BurstRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0167 (square_key)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0184 (addFieldVal cursorVal)

variable {w : ℕ}

/-- The physical ranges carry the shared writer's ordered endpoint banks, with each
declared shared width bounded by their common stride. -/
structure Layout.LastWriteFields (l : Layout) (rows : ℕ → Range w) : Prop where
  /-- First endpoint of the original pair. -/
  first : ∀ t < l.groups, ∀ s < t, (rows (l.rowIndex s t)).dstA.val = l.view s t
  /-- Second endpoint in the reverse bank. -/
  second : ∀ t < l.groups, ∀ s < t, (rows (l.rowIndex s t)).dstB.val = l.view t s
  /-- The stride covers the complete shared payload, including selectors. -/
  width : ∀ t < l.groups, ∀ s < t, (rows (l.rowIndex s t)).width.val ≤ l.stride

/-- All shared descriptor columns survive the scheduler. This applies directly to
the emitted record words after the count update and also to the image before it. -/
theorem Layout.shared_range_fields (l : Layout) {tab : TableLayout} {row : ℕ → TableRow}
    {src before : ℕ → ℕ} {m : Memory w} (image : tab.Image row before (readings m))
    (al : tab.Allocated w) (recordBase : tab.records = l.records)
    (count : tab.count = l.dataCount + l.groups.choose 2)
    (records : ∀ t < l.groups, ∀ s < t, ∀ j : Fin 7,
      before (l.address (l.rowIndex s t)+j.val) = l.row src s t j)
    {s t : ℕ} (hs : s < t) (ht : t < l.groups) :
    let r := tableRange tab m (l.rowIndex s t)
    r.kind.val = 0 ∧ r.teamA.val = src (l.owners+s) ∧ r.teamB.val = src (l.owners+t) ∧
      r.width.val = l.selectors+l.crossWidth src s t ∧ r.source.val = 0 ∧
      r.dstA.val = l.view s t ∧ r.dstB.val = l.view t s := by
  let i := l.rowIndex s t
  have hi : i < tab.count := count ▸ l.index_lt hs ht
  let base := cursorAt (Fin.ofNat _ tab.records : Word w) 7 i
  have cap := al.address (tab.contains_record hi (by decide : 6 < 7))
  have bv : base.val = tab.records+i*7 := cursorVal tab.records 7 i (by omega)
  have column (j : Fin 7) : readings m (base + Fin.ofNat _ j.val).val = l.row src s t j := by
    have inside := tab.contains_record hi j.isLt
    rw [addFieldVal _ _ (by have := j.isLt; omega), bv,
      show tab.records+i*7+j.val = 7*i+tab.records+j.val by omega,
      image.outside _ (al.separate .records .widths _ (by decide) inside)
        (al.separate .records .ordinals _ (by decide) inside)
        (al.separate .records .offsets _ (by decide) inside)
        (al.separate .records .used _ (by decide) inside)]
    simpa only [Layout.address,← recordBase,Nat.add_comm (7*i) tab.records] using records t ht s hs j
  refine ⟨?_,column 1,column 2,column 3,column 4,column 5,column 6⟩
  change readings m base.val = 0
  simpa [Layout.row] using column 0

/-- The actual scheduler image and the shared emitter's exact seven-word rows supply
all fields needed for last-writer reconstruction. -/
theorem Layout.LastWriteFields.of_scheduled {l : Layout} {tab : TableLayout} {row : ℕ → TableRow}
    {src before : ℕ → ℕ} {m : Memory w} (image : tab.Image row before (readings m))
    (al : tab.Allocated w) (fit : l.Fits w src) (recordBase : tab.records = l.records)
    (count : tab.count = l.dataCount + l.groups.choose 2)
    (records : ∀ t < l.groups, ∀ s < t, ∀ j : Fin 7,
      before (l.address (l.rowIndex s t)+j.val) = l.row src s t j) :
    l.LastWriteFields (tableRange tab m) := by
  have cols t ht s hs := l.shared_range_fields image al recordBase count records (s := s) (t := t) hs ht
  exact ⟨fun t ht s hs => (cols t ht s hs).2.2.2.2.2.1,
    fun t ht s hs => (cols t ht s hs).2.2.2.2.2.2,
    fun t ht s hs => (cols t ht s hs).2.2.2.1 ▸ fit.widthFit t ht s hs⟩

/-- The shared pass's completed image supplies all recorded columns for the scheduler. -/
theorem Layout.LastWriteFields.of_image {l : Layout} {tab : TableLayout} {row : ℕ → TableRow}
    {src before : ℕ → ℕ} {m : Memory w} (shared : l.Image src (l.dataCount+l.groups.choose 2) before)
    (image : tab.Image row before (readings m)) (al : tab.Allocated w) (fit : l.Fits w src)
    (recordBase : tab.records = l.records) (count : tab.count = l.dataCount+l.groups.choose 2) :
    l.LastWriteFields (tableRange tab m) :=
  of_scheduled image al fit recordBase count (fun t ht s hs => shared.rows t ht s hs (l.index_lt hs ht))

private theorem index_covered (l : Layout) {i : ℕ} (hi : l.dataCount ≤ i)
    (endAt : i < l.dataCount+l.groups.choose 2) : ∃ t < l.groups, ∃ s < t, i = l.rowIndex s t := by
  have find (n : ℕ) (lt : i < l.dataCount+n.choose 2) : ∃ t < n, ∃ s < t, i = l.rowIndex s t := by
    induction n with
    | zero => simp at lt; omega
    | succ n ih =>
      by_cases prior : i < l.dataCount+n.choose 2
      · obtain ⟨t,ht,s,hs,eq⟩ := ih prior
        exact ⟨t,ht.trans n.lt_succ_self,s,hs,eq⟩
      · rw [choose_succ_two] at lt
        exact ⟨n,n.lt_succ_self,i-(l.dataCount+n.choose 2),by omega,by dsimp [Layout.rowIndex]; omega⟩
  exact find l.groups endAt

private theorem key_inj {g u v x y : ℕ} (hv : v < g) (hy : y < g) (eq : u*g+v = x*g+y) :
    u = x ∧ v = y := by
  have hdiv := congrArg (· / g) eq
  rw [Nat.mul_comm u g,Nat.mul_comm x g] at hdiv
  have hmod := congrArg (· % g) eq
  have hg : 0 < g := Nat.zero_lt_of_lt hv
  simpa only [Nat.mul_add_div hg, Nat.div_eq_of_lt hv,Nat.div_eq_of_lt hy,Nat.add_zero,
    Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hy] using And.intro hdiv hmod

private theorem destination_key {l : Layout} {rows : ℕ → Range w} (fields : l.LastWriteFields rows)
    (team : Word w) {s t : ℕ} (hs : s < t) (ht : t < l.groups) {mode : Role} {d : Reg}
    (hd : d ∈ mode.destinations) : ∃ k < l.groups^2,
    ((rows (l.rowIndex s t)).bank team d).val = l.banks+l.stride*k ∧
      (k = s*l.groups+t ∨ k = t*l.groups+s) := by
  have cases : d = 13 ∨ d = 14 := by cases mode <;> simp_all [Role.destinations]
  rcases cases with rfl | rfl
  · exact ⟨_,square_key (hs.trans ht) ht,fields.first t ht s hs,Or.inl rfl⟩
  · exact ⟨_,square_key ht (hs.trans ht),fields.second t ht s hs,Or.inr rfl⟩

private theorem ordered_span {l : Layout} {a b : ℕ} (h : a < b) :
    l.banks+l.stride*a+l.stride ≤ l.banks+l.stride*b := by
  have n := Nat.mul_le_mul_left l.stride h
  rw [Nat.mul_succ] at n
  omega

/-- Every selected destination of the pair has this bit as its last writer. This applies
to both local shared stores and the single store of either remote receiving role. -/
theorem Layout.shared_lastWrite {l : Layout} {rows : ℕ → Range w} (fields : l.LastWriteFields rows)
    (room : l.banks+l.stride*l.groups^2 ≤ 2^w) (team : Word w) {s t j : ℕ}
    (hs : s < t) (ht : t < l.groups) {mode : Role}
    (sel : (rows (l.rowIndex s t)).selected team = some (some mode))
    (hj : j < (rows (l.rowIndex s t)).width.val) (d : Reg) (hd : d ∈ mode.destinations) :
    LastWrite rows team (l.dataCount+l.groups.choose 2) (l.rowIndex s t) mode j
      (((rows (l.rowIndex s t)).bank team d).val+j) := by
  obtain ⟨k,hk,bk,orient⟩ := destination_key fields team hs ht hd
  have width := fields.width t ht s hs
  apply LastWrite.of_intervals (l.index_lt hs ht) hj sel d hd rfl
  · intro e he
    obtain ⟨v,hv,be,_⟩ := destination_key fields team hs ht he
    have before := ordered_span (l := l) hv
    omega
  · intro e he
    obtain ⟨v,hv,be,_⟩ := destination_key fields team hs ht he
    rcases lt_trichotomy v k with h | h | h
    · have before := ordered_span (l := l) h
      omega
    · rw [be,bk,h]
      exact Or.inl rfl
    · have before := ordered_span (l := l) h
      omega
  · intro n hin hn next hnsel e he
    have begins : l.dataCount ≤ l.rowIndex s t := by dsimp [Layout.rowIndex]; omega
    obtain ⟨t',ht',s',hs',rfl⟩ := index_covered l (begins.trans hin.le) hn
    obtain ⟨v,hv,be,orient'⟩ := destination_key fields team hs' ht' he
    have w' := fields.width t' ht' s' hs'
    have endFit := ordered_span (l := l) hv
    refine ⟨by omega,?_⟩
    have ne : k ≠ v := by
      intro eq
      rcases orient with hk' | hk' <;> rcases orient' with hv' | hv' <;> rw [hk',hv'] at eq
      · obtain ⟨rfl,rfl⟩ := key_inj ht ht' eq
        exact Nat.lt_irrefl _ hin
      · have ⟨_,_⟩ := key_inj ht (hs'.trans ht') eq
        omega
      · have ⟨_,_⟩ := key_inj (hs.trans ht) ht' eq
        omega
      · obtain ⟨rfl,rfl⟩ := key_inj (hs.trans ht) (hs'.trans ht') eq
        exact Nat.lt_irrefl _ hin
    rcases Nat.lt_or_gt_of_ne ne with h | h <;> have := ordered_span (l := l) h <;> omega


/-- The first endpoint's actual store is final at the forward ordered view. -/
theorem Layout.shared_lastWrite_A {l : Layout} {rows : ℕ → Range w} (fields : l.LastWriteFields rows)
    (room : l.banks+l.stride*l.groups^2 ≤ 2^w) (team : Word w) {s t j : ℕ}
    (hs : s < t) (ht : t < l.groups) {mode : Role}
    (sel : (rows (l.rowIndex s t)).selected team = some (some mode))
    (hj : j < (rows (l.rowIndex s t)).width.val) (writesA : 13 ∈ mode.destinations) :
    LastWrite rows team (l.dataCount+l.groups.choose 2) (l.rowIndex s t) mode j (l.view s t+j) := by
  rw [← fields.first t ht s hs]
  exact shared_lastWrite fields room team hs ht sel hj 13 writesA

/-- The second endpoint's actual store is final at the reverse ordered view. -/
theorem Layout.shared_lastWrite_B {l : Layout} {rows : ℕ → Range w} (fields : l.LastWriteFields rows)
    (room : l.banks+l.stride*l.groups^2 ≤ 2^w) (team : Word w) {s t j : ℕ}
    (hs : s < t) (ht : t < l.groups) {mode : Role}
    (sel : (rows (l.rowIndex s t)).selected team = some (some mode))
    (hj : j < (rows (l.rowIndex s t)).width.val) (writesB : 14 ∈ mode.destinations) :
    LastWrite rows team (l.dataCount+l.groups.choose 2) (l.rowIndex s t) mode j (l.view t s+j) := by
  rw [← fields.second t ht s hs]
  exact shared_lastWrite fields room team hs ht sel hj 14 writesB

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeRouteChecks

/-! # The padding and relay checks on the scheduler's actual table image

Both read-only checks consume the memory produced by the preceding interval and
offset passes. The word-level relay room follows from the two oriented leg lengths
and the allocated arrays.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Transmission

variable {w : ℕ}

/-- On the allocated scheduling image the actual padding and relay scans have the
physical Boolean tests as their complete and sound conditions. Every return preserves
the complete external memory, including the received common broadcast. -/
theorem route_checks {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ}
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : l.Image row before (readings m)) (al : l.Allocated w) (ordered : l.Ordered)
    (rowsFit : l.RowsFit w row) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (f : BroadcastFrame) (im : f.At (readings pub) before) (fit : f.Fits w (pub 0).val)
    (teams : f.teams = l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity) :
    let width := tableWidth l row teams
    let len := fun x y => l.partnerLength row x f.team y
    NativeLinkCheck pub mac (.seq checkPadding checkRelays) s m
      (f.linkCheckTicks (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots +
        relayCheckCost l.teams len)
      ((∀ v : Fin f.teams, v.val ≠ f.team → f.ZeroFrom (readings m) (f.usedPrefix fit width v) v) ∧
        RelayChecks l.teams len (readings pub) (readings m) f.team) := by
  intro width len
  have atFrame := image.broadcast_of_ordered ordered hf im
  have a := Schedule.of_table image al pub hf loaded f atFrame fit teams capacity
  have chk := checkPadding_schedule f pub mac s m atFrame fit width a.table a.pair a.capacity
  apply chk.seq
  intro t
  have fld (j : ℕ) (hj : j ≤ 20) : readings m (l.frame+j) = before (l.frame+j) :=
    image.before_records ordered (by have := ordered.frame; omega)
  have state : l.frameFields (readings m) := by
    simpa only [TableLayout.frameFields,fld 1 (by decide),fld 12 (by decide),fld 13 (by decide),
      fld 16 (by decide),fld 17 (by decide),fld 18 (by decide),fld 20 (by decide)] using loaded
  have relay := checkRelays_test pub mac al row t m rowsFit hf state atFrame.1 (fit.own.trans_eq teams)
    image.widths (image.relayRooms al (readings pub) hf loaded f atFrame fit capacity)
  have keep {z : Bank w} {mz : Memory w} (h : RelayState l (readings m) f.team l.teams (.ofWords z mz)) : mz = m :=
    funext fun i => Fin.ext (congrFun h.2.1 i)
  constructor
  · intro valid
    obtain ⟨es,z,mz,run,ct,post⟩ := relay.complete valid
    exact ⟨es,z,keep post ▸ run,ct⟩
  · intro es z mz run
    obtain ⟨valid,post⟩ := relay.sound run
    exact ⟨keep post,valid⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end
