module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0471
public import OAI.Computability.BorderVNP.PlaneProof.S0450
public import OAI.Computability.BorderVNP.PlaneProof.S0447B
public import OAI.Computability.BorderVNP.PlaneProof.S0383
public import OAI.Computability.BorderVNP.PlaneProof.S0274
public import OAI.Computability.BorderVNP.PlaneProof.S0466B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockRawGroup

/-! # The native owned-group clock on one processor's actual receiving intervals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube BorderVNP.Cube.Tally Physical Physical.Owned Scatter Padding.Banks
open TeamRows TeamRowSources TeamRowClock RoutingISA.CubeArena RoutingISA.OwnedStages VPVNP.BurstRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0460B (diagonalRoleReturn)

variable {a : CubeArena.Layout} {w frame team : ℕ} {decl : LengthDeclaration a.n a.header.d} {copies : 1 ≤ a.K}
variable {owner : Fin a.header.d → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {original m mt : Memory w} {r t : Bank w} {es : List (TeamRAM.Event w)}

set_option maxHeartbeats 1600000

/-- Measure the callback selected by the genuine quotient and remainder,
including its stores and the three cursor values required by the row induction. -/
theorem rawVisit_measured (P : a.RawInputs frame team decl copies owner pub original)
    (views : LocalReceived a frame team decl owner original) (q : Fin (a.header.d*a.header.d)) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    let src := source l a.powerBase a.n
    wordOwner owner (q.val/l.d) = team → (∀ x ∈ src, m x = original x) →
    readings r 7 = a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q.val →
    TeamRowPrepare.ReadyRow l (readings m) q.val (.ofWords r m) →
    Runs pub mac (if q.val/l.d = q.val%l.d then diagonalRole a.n a.b a.h a.K a.s else strictRole a.n a.b a.h a.K a.s) r m es t mt →
    traceCost es ≤ physicalCostAt l a.header.blocks a.b a.h a.K a.s decl.1 q.val ∧
      (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7+(if q.val/l.d = q.val%l.d then 0 else 3*strictVertices a.n l.d a.header.blocks) ∧
      readings t 22 = q.val ∧ readings t 23 = l.d*l.d := by
  intro l src owned same cursor prep run
  let v := pairAt a.header.d q
  have keyAt : key v = q.val := congrArg Fin.val (finProdFinEquiv.apply_symm_apply q)
  have digits := key_digits v
  rw [keyAt] at digits
  change wordOwner owner (q.val/a.header.d) = team at owned
  have owns : owner v.1 = team := by simpa only [digits.1,wordOwner,dite_eq_left v.1.isLt] using owned
  have equal : q.val/l.d = q.val%l.d ↔ v.1 = v.2 := by
    change q.val/a.header.d = q.val%a.header.d ↔ _
    rw [digits.1,digits.2]
    exact ⟨Fin.ext,congrArg Fin.val⟩
  rw [physicalCostAt_pair l a.header.blocks a.b a.h a.K a.s decl.1 q]
  change traceCost es ≤ physicalRoleTicks a.header.blocks a.b a.h a.K a.s decl.1 v.1 v.2 ∧ _
  have strict (p : Symbols a.header.d) (high : Bool) (order : oriented p high = v) (different : v.1 ≠ v.2) :
      traceCost es ≤ physicalRoleTicks a.header.blocks a.b a.h a.K a.s decl.1 v.1 v.2 ∧
        (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7+3*strictVertices a.n l.d a.header.blocks ∧
        readings t 22 = q.val ∧ readings t 23 = l.d*l.d := by
    have ho := order.symm ▸ owns
    have k : key (oriented p high) = q.val := (congrArg key order).trans keyAt
    have path := (ite_eq_right (different ∘ equal.mp)) ▸ run
    obtain ⟨cost,keep,endAt,next,limit⟩ := rawStrictRole_measured P views p high ho same (k.symm ▸ cursor) (k.symm ▸ prep) path
    rw [order] at cost
    exact ⟨cost,keep,endAt,next.trans k,limit⟩
  rcases lt_trichotomy v.1 v.2 with lo | eq | hi
  · rw [ite_eq_right (lo.ne ∘ equal.mp)]
    exact strict ⟨v,lo⟩ false rfl lo.ne
  · simp only [ite_eq_left (equal.mpr eq),Nat.add_zero]
    have k : key (v.1,v.1) = q.val := by rw [eq,show (v.2,v.2) = v from Prod.ext eq.symm rfl]; exact keyAt
    have path := (ite_eq_left (equal.mpr eq)) ▸ run
    have cost := rawDiagonalRole_cost P v.1 same (k.symm ▸ prep) path
    obtain ⟨keep,endAt,next,limit⟩ := diagonalRoleReturn P v.1 same (k.symm ▸ prep) path
    exact ⟨by rwa [← eq],keep,endAt,next.trans k,limit⟩
  · rw [ite_eq_right (hi.ne' ∘ equal.mp)]
    exact strict ⟨v.swap,hi⟩ true rfl hi.ne'

/-- Every returning native traversal at this team fits its schedule's allowance,
even when other teams' packet selectors, row claims, or histories are invalid. -/
theorem rawOwnedGroups_traceCost (P : a.RawInputs frame team decl copies owner pub original)
    (views : LocalReceived a frame team decl owner original)
    (run : Runs pub mac (ownedGroups a.n a.b a.h a.K a.s) r original es t mt) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    traceCost es ≤ 4+(TeamRows.ticks l (wordOwner owner) (physicalCostAt l a.header.blocks a.b a.h a.K a.s decl.1)+11) := by
  intro l
  let old (m : Memory w) := ∀ x ∈ source l a.powerBase a.n, m x = original x
  let I (q : ℕ) (v : Word w) (m : Memory w) :=
    old m ∧ v.val = a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q
  have inv (m : Memory w) (same : old m) :=
    source_inventory (l := l) P.fields P.directory P.owners same
  have visit (q : ℕ) (hq : q < l.d*l.d)
      (owned : wordOwner owner (q/l.d) = l.teamID) (u : Bank w) (mu : Memory w) (same : old mu)
      (cursor : readings u 7 = a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q)
      (prep : TeamRowPrepare.ReadyRow l (readings mu) q (.ofWords u mu)) (ys v mv)
      (path : Runs pub mac (if q/l.d=q%l.d then diagonalRole a.n a.b a.h a.K a.s else strictRole a.n a.b a.h a.K a.s) u mu ys v mv) :=
    rawVisit_measured P views ⟨q,hq⟩ owned same cursor prep path
  obtain ⟨H,zero,_⟩ := ownedGroups_return_induction a.n a.header.blocks a.b a.h a.K a.s l (wordOwner owner)
    (fun _ => old) a.vertexBase P.fits P.seed.frame (fun _ _ => rfl) (fun _ => inv) (fun _ _ _ _ same => same)
    (fun q hq owned u mu same cursor prep ys v mv path => by
      obtain ⟨_,keep,ret⟩ := visit q hq owned u mu same cursor prep ys v mv path
      exact ⟨fun x hx => (keep x hx).trans (same x hx),ret⟩) run
  apply ownedHistory_traceCost (wordOwner owner) (physicalCostAt l a.header.blocks a.b a.h a.K a.s decl.1) H I
  · exact ⟨fun _ _ => rfl,by simpa only [vertexPrefix,Finset.range_zero,Finset.sum_empty,Nat.mul_zero,Nat.add_zero,readings] using zero⟩
  · intro j _ k mem h miss
    exact ⟨h.1,by simpa only [vertexPrefix,Finset.sum_range_succ,miss,false_and,ite_false,Nat.add_zero] using h.2⟩
  · intro j hj k mem h
    exact (inv mem h.1).2.2 _ (pairAt l.d ⟨j,hj⟩).1.isLt
  · intro j hj u mu ys v mv h owned prep path
    obtain ⟨cost,keep,out,_⟩ := visit j hj owned u mu h.1 h.2 prep ys v mv path
    refine ⟨cost,fun x hx => (keep x hx).trans (h.1 x hx),?_⟩
    change readings v 7 = _
    have cur : readings u 7 = _ := h.2
    change readings v 7 = readings u 7+(if j/l.d=j%l.d then 0 else 3*strictVertices a.n l.d a.header.blocks) at out
    rw [out,cur]
    by_cases eqn : j/l.d=j%l.d <;> simp [vertexPrefix,Finset.sum_range_succ,owned,eqn,Nat.mul_add,Nat.add_assoc]

/-- Raw words on the incident sides and an installed finite arena suffice for
the measured physical row clock. The lengths are needed only at owned sides. -/
theorem rawOwnedGroups_of_words (a : CubeArena.Layout) (frame team : ℕ) (decl : LengthDeclaration a.n a.header.d)
    (copies : 1 ≤ a.K) (owner : Fin a.header.d → ℕ) (room : a.ReplayRoom w frame)
    (words : a.ScannerWords frame team decl.1.val owner (readings pub) (readings original) decl.2)
    (views : LocalReceived a frame team decl owner original)
    (run : Runs pub mac (ownedGroups a.n a.b a.h a.K a.s) r original es t mt) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    traceCost es ≤ 4+(TeamRows.ticks l (wordOwner owner) (physicalCostAt l a.header.blocks a.b a.h a.K a.s decl.1)+11) :=
  rawOwnedGroups_traceCost (a.rawInputs_of_words frame team decl copies owner pub original
    room.axes room.alphabet room.payload room.positive room.primary room.stopFit room.fixedFit room.capFit words) views run

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockReportWords

/-! # Supplemental records and counts after a native report return

The report pass writes one binding for each original marked position and
one padding binding per retained site. Each cell's two counters describe
the exact consecutive scalar array left at its allocated supplemental address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellSparse CellSparse.Packet CellPacket Packing.BottomReports
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0258 (append_words)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0421B (row_length)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0471 (bundleCursor_tape)

private theorem previous_count (bs : List ReportBundle) (q : LocalReportCursor) :
    (bs.foldl LocalReportCursor.advance q).previousRows=q.previousRows+(bindingRows bs q).length := by
  have nrows (f : Writer.Frame) (rel : ℕ → ℕ) (n : ℕ) : (f.rows rel n).length=n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [Writer.Frame.rows,ih]
  induction bs generalizing q with
  | nil => simp [bindingRows]
  | cons b bs ih =>
    simp only [List.foldl_cons,ih,LocalReportCursor.advance,bindingRows,List.length_append,ReportBundle.rows,
      nrows,List.length_cons,List.length_nil]
    omega

private theorem bundle_words (l : ReportLayout) (bs : List ReportBundle) (q : LocalReportCursor) (m : ℕ → ℕ)
    (resident : ∀ b∈bundleWrites l bs q, WordsAt m b.address b.data) :
    WordsAt m q.supplement ((bindingRows bs q).flatMap record) := by
  induction bs generalizing q with
  | nil => exact fun i => i.elim0
  | cons b bs ih =>
    rw [bindingRows,List.flatMap_append]
    apply append_words
    · apply resident ⟨q.supplement,(b.rows q).flatMap record⟩
      exact List.mem_append_left _ (by simp [ReportBundle.writes])
    · have next := ih (q.advance b) (fun x hx => resident x (List.mem_append_right _ hx))
      simpa only [LocalReportCursor.advance,row_length,Nat.add_assoc] using next

/-- The real array of checker records and its two scalar counts at one
global cell's pre-task addresses. The cursor is the one at entry to this cell. -/
def ReportCell.SupplementStored {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (m : ℕ → ℕ) : Prop :=
  let rows := bindingRows c.bundles (c.localStart q)
  WordsAt m (l.supplement+c.number*l.supplementStride) (rows.flatMap record) ∧
    m (l.counters+2*c.number)=rows.length ∧ m (l.counters+2*c.number+1)=(rows.flatMap record).length

private theorem cell_stored {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (m : ℕ → ℕ)
    (resident : ∀ b∈c.writes q, WordsAt m b.address b.data) : c.SupplementStored q m := by
  have binds := bundle_words l c.bundles (c.localStart q) m (fun b hb =>
    resident b (List.mem_append_left _ (List.mem_append_right _ hb)))
  let stop := c.localEnd q
  let diff := stop.supplement-(l.supplement+c.number*l.supplementStride)
  have both := resident ⟨l.counters+2*c.number,[stop.previousRows,diff]⟩
    (List.mem_append_right _ List.mem_cons_self)
  have count : m (l.counters+2*c.number)=stop.previousRows := both ⟨0,(by decide : 0<2)⟩
  have words : m (l.counters+2*c.number+1)=diff := both ⟨1,(by decide : 1<2)⟩
  have rows := previous_count c.bundles (c.localStart q)
  have endAt := (bundle_fold_fields c.bundles (c.localStart q)).2.2.2
  change stop.previousRows=0+_ at rows
  change stop.supplement=l.supplement+c.number*l.supplementStride+supplementWords c.bundles at endAt
  refine ⟨binds,count.trans (by simpa only [Nat.zero_add] using rows),words.trans ?_⟩
  change stop.supplement-(l.supplement+c.number*l.supplementStride)=_
  rw [endAt,Nat.add_sub_cancel_left,binding_words]
  rfl

private def StoredCells {l : ReportLayout} (m : ℕ → ℕ) : List (ReportCell l) → ReportCursor → Prop
  | [],_ => True
  | c::cs,q => c.SupplementStored q m ∧ StoredCells m cs (c.after q)

private theorem stored_cells {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (m : ℕ → ℕ)
    (resident : ∀ b∈cellWrites cs q, WordsAt m b.address b.data) : StoredCells m cs q := by
  induction cs generalizing q with
  | nil => trivial
  | cons c cs ih =>
    exact ⟨cell_stored c q m (fun x hx => resident x (List.mem_append_left _ hx)),
      ih (c.after q) (fun x hx => resident x (List.mem_append_right _ hx))⟩

private theorem stored_at {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (m : ℕ → ℕ)
    (stored : StoredCells m cs q) (i : Fin cs.length) :
    cs[i].SupplementStored ((cs.take i.val).foldl (fun z c => c.after z) q) m := by
  induction cs generalizing q with
  | nil => exact i.elim0
  | cons c cs ih =>
    cases i using Fin.cases with
    | zero => exact stored.1
    | succ j => exact ih (c.after q) stored.2 j

private theorem binding_tape (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle) (q : LocalReportCursor) :
    bindingRows (tapeBundles a p bs) q=bindingRows bs q := by
  induction bs generalizing p q with
  | nil => rfl
  | cons b bs ih =>
    change b.rows q++bindingRows (tapeBundles a (p+b.useCount) bs) (q.advance b)=_
    rw [ih]
    rfl

private theorem stored_tape {l : ReportLayout} (a : ℕ → Bool) (p : ℕ) (cs : List (ReportCell l))
    (q : ReportCursor) (m : ℕ → ℕ) : StoredCells m (tapeCells a p cs) q ↔ StoredCells m cs q := by
  induction cs generalizing p q with
  | nil => rfl
  | cons c cs ih =>
    have tail : (c.withTape a p).after q=c.after q := bundleCursor_tape ..
    have binds : bindingRows (c.withTape a p).bundles ((c.withTape a p).localStart q)=bindingRows c.bundles (c.localStart q) :=
      binding_tape ..
    simp only [tapeCells,StoredCells,tail,ih,ReportCell.SupplementStored,binds]
    rfl

variable {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    {pre : DiagonalTallyAllocation.BeforeTasks} {post : DiagonalTallyAllocation.AfterTasks} {banks : CellBanks.Layout}

/-- At every actual native report return the original physical cell has its
ordered binding words and exact record and scalar counts, independently of
the count digits and expanded use flags consumed by that return. -/
theorem report_return_supplement (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub m cs q description) (x : Returns prepareCellReports pub mac s m)
    (i : Fin cs.length) : cs[i].SupplementStored ((cs.take i.val).foldl (fun z c => c.after z) q) (readings x.val.2.2) := by
  let tape := (reportReturnEquiv seed mac s).symm x
  let rows := cellsOfTape cs tape
  have real := (reportReturnEquiv_spec seed mac s tape).2.2
  rw [show reportReturnEquiv seed mac s tape=x from Equiv.apply_symm_apply ..,prepareWrites_image] at real
  have chosen : ReportAllocation pre post banks l rows q := alloc.tape _ _
  have stored := stored_cells rows q (readings x.val.2.2) (fun b hb => by
    rw [real]
    exact writes_readback _ _ chosen.prepareWrites_pairwise _ (List.mem_append_left _ hb))
  exact stored_at cs q _ ((stored_tape _ _ cs q _).mp stored) i

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeHostScatterPhysicalReadback

/-! # Genuine crossing words after the four native control producers

The endpoint owner's scatter starts from its recovered physical banks.
The subsequent compact directory and control-row writes preserve this
absolute destination inside the cell's supplied block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open Physical NativeIntervals HostAddress Crossing Tally VPVNP.MotifBase
open RoutingISA VPVNP.BurstRAM FiniteEvaluator.OpenSuffix

variable {D m n d blocks b h K s : ℕ} {P : Type*} {bits : P → ℕ} {Cell Team : Type}
variable {N : Network D P bits} {cell : N.Site → Cell} {il : NativeIntervals.Layout}
variable {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin il.count}
variable {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {hz : d^(n+1)=il.alphabet}
variable {i : Fin (n+1)} {team : Fin d → Team} {number : Team ↪ ℕ}
variable {w : ℕ} {pub : Team → Arg → Word w} {mac : Team → TeamOpcode.Macros w 8}
variable {before dir : Team → ℕ → ℕ} {initial : Team → Memory w}
variable {single : SingleSlot n d blocks (h*b) → Bool} {ends : Packet n d blocks → Ends n → Fin (h*b) → Bool}
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ blocks*(h*b))

/-- Host layout decoded from each original team's public frame and returned ownership memory. -/
abbrev hostLayout (pub : Team → Arg → Word w) (mem : Team → Memory w) (t : Team) :=
  Layout.fromFrame (pub t 0).val (readings (mem t))

/-- The sparse row is visited at the exact owner of the chosen endpoint. Its
word after the host copy is the routed assignment's physical endpoint bit. -/
theorem crossing_after_host (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) (side : Bool)
    (data : ∀ t, ResidentRows (hostLayout pub initial t) il (before t) (dir t) (readings (initial t)) n d blocks b h K s)
    (rows : ∀ t, PhysicalRows N cell il (before t) ord row cells label (productCode n d il.alphabet hz))
    (img : ∀ t, il.Image (before t) il.count (dir t))
    (teamID : ∀ t, (hostLayout pub initial t).team = number t)
    (cellOwner : ∀ t c, readings (initial t) ((hostLayout pub initial t).cells+2*cells c) = number (team (label c i)))
    (separate : ∀ t, (hostLayout pub initial t).SeparateDestinations (readings (initial t)))
    (banks : EndBanks i team (fun t => (hostLayout pub initial t).packets) (fun t => (hostLayout pub initial t).singles)
      (fun t => readings (initial t)) single ends K s) :
    let q := packedSlotEmbedding N cell ord label blocks (h*b) cap ⟨e,j⟩
    let t := endOwner i team side q.1
    let l := hostLayout pub initial t
    let mem := readings (initial t)
    l.prefix mem l.count (l.dest mem (row (ord e)).val side+j.val)=(readEnd single ends side q).toNat := by
  intro q t l mem
  let k := row (ord e)
  have col := (data t).crossing (rows t) e j
  change l.cell mem k.val false = cells (crossSrc N cell e) ∧ l.cell mem k.val true = cells (crossDst N cell e) ∧
    l.width mem k.val = N.width e.val at col
  have labelEq := (packedSlot_address N cell ord label blocks (h*b) cap e j).1
  have own : l.Owned mem k.val side := by
    refine ⟨fun eq => (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)) (col.2.2.symm.trans eq),?_,?_⟩
    · intro eq
      exact e.property (cells.injective (col.1.symm.trans (eq.trans col.2.1)))
    · change mem (l.cells+2*l.cell mem k.val side) = l.team
      rw [teamID t]
      cases side with
      | false =>
        rw [col.1]
        exact (cellOwner t _).trans (congrArg number (congrArg (fun p => endOwner i team false p) labelEq).symm)
      | true =>
        rw [col.2.1]
        exact (cellOwner t _).trans (congrArg number (congrArg (fun p => endOwner i team true p) labelEq).symm)
  have inRange : k.val < l.count := (data t).count.symm ▸ k.isLt
  have within : j.val < l.width mem k.val := by rw [col.2.2]; exact j.isLt
  rw [l.prefix_owned_bit (separate t) inRange le_rfl own within]
  rw [(data t).source_eq (rows t) (img t) cap e j side]
  exact banks.read q.1.1 q.1.2 q.2 side

/-- The actual successful control run preserves each word copied into the supplied
block wherever the two directory outputs and both per-owned-cell tables are disjoint. -/
theorem read_host_after_controls {p : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r z : Bank w}
    {mem mz : Memory w} {es : List (TeamRAM.Event w)} (H : Inputs)
    (ready : Ready H (p 0).val (readings mem) w) (run : Runs p mac code r mem es z mz)
    (addr : ℕ) (ranges : addr < H.bundles.ranges ∨ H.bundles.ranges+2*H.bundles.cells ≤ addr)
    (bundle : addr < H.bundles.output ∨ H.bundles.output+6*Packing.BundleDirectory.«prefix» H.groups H.bundles.cells ≤ addr)
    (ctrl : ¬ H.control.outputs addr) : readings mz addr = hostImage (p 0).val (readings mem) addr := by
  have im := ((FiniteEvaluator.OpenSuffix.run H ready).sound run).2
  change readings mz = H.image (p 0).val (readings mem) at im
  rw [im,Inputs.image,CellControlRows.Layout.published,Function.update_of_ne (fun eq => ctrl (.inr (.inr eq))),
    CellControlRows.image_outside H.control _ le_rfl ctrl,Inputs.bundleImage,H.bundles.image_outside _ _ _ _ ranges bundle]

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end
