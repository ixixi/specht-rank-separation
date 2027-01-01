module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0443
public import OAI.Computability.BorderVNP.PlaneProof.S0460B
public import OAI.Computability.BorderVNP.PlaneProof.S0328
public import OAI.Computability.BorderVNP.PlaneProof.S0176
public import OAI.Computability.BorderVNP.PlaneProof.S0459B
public import OAI.Computability.BorderVNP.PlaneProof.S0420
public import OAI.Computability.BorderVNP.PlaneProof.S0458B
public import OAI.Computability.BorderVNP.PlaneProof.S0217
public import OAI.Computability.BorderVNP.PlaneProof.S0262

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockRawRows

/-! # Measuring a returned row from the unvalidated local receive buffer

The native packet stage recovers the selectors of the visited row. Its own
checker forces the received cut length to be the subtotal for these selectors.
This identifies every received cut bit with an actual packet lane or singleton
slot of this row, independently of declarations or guesses on other teams.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube BorderVNP.Cube.Tally Physical Physical.Owned Scatter Padding.Banks
open TeamRows TeamRowSources TeamRowClock RoutingISA.CubeArena RoutingISA.OwnedStages VPVNP.BurstRAM

variable {a : CubeArena.Layout} {w frame team : ℕ} {decl : LengthDeclaration a.n a.header.d} {copies : 1 ≤ a.K}
variable {owner : Fin a.header.d → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
set_option maxHeartbeats 1600000

variable {original m mt : Memory w} {r t : Bank w} {es : List (TeamRAM.Event w)}

/-- Each owned endpoint contains a list of bits of its advertised length.
Even the two lists at a co-located pair may be supplied independently. -/
def LocalReceived (a : CubeArena.Layout) {w : ℕ} (frame team : ℕ) (decl : LengthDeclaration a.n a.header.d)
    (owner : Fin a.header.d → ℕ) (original : Memory w) : Prop :=
  let l := a.scanner frame team decl.1.val a.rowSelectorBits
  ∀ p high, owner (oriented p high).1 = team → ∃ xs : List Bool,
    xs.length = SharedRows.reserved a.header.blocks a.K a.h decl p ∧
      Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) original (l.view (key (oriented p high))) xs

/-- Measure a genuine strict return from its current raw bits and decoded arena.
Only the returned checker at this endpoint is needed to recover its cut length. -/
theorem rawStrictRole_measured (P : a.RawInputs frame team decl copies owner pub original)
    (views : LocalReceived a frame team decl owner original)
    (p : Symbols a.header.d) (high : Bool) (owned : owner (oriented p high).1 = team) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    let q := key (oriented p high)
    let src := source l a.powerBase a.n
    (∀ x ∈ src, m x = original x) →
    readings r 7 = a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q →
    TeamRowPrepare.ReadyRow l (readings m) q (.ofWords r m) →
    Runs pub mac (strictRole a.n a.b a.h a.K a.s) r m es t mt →
    traceCost es ≤ physicalRoleTicks a.header.blocks a.b a.h a.K a.s decl.1 (oriented p high).1 (oriented p high).2 ∧
      (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7+3*strictVertices a.n l.d a.header.blocks ∧
      readings t 22 = q ∧ readings t 23 = l.d*l.d := by
  intro l q src same cursor prep run
  obtain ⟨xs,size,read⟩ := views p high owned
  let width := rowSelectorBits a.n a.header.d a.header.blocks a.K a.h decl.1 (Sym2.mk p.val.1 p.val.2)
  have fit : width ≤ xs.length := size ▸ Nat.le_add_right ..
  have plen : (xs.take width).length = width := by simp only [List.length_take,Nat.min_eq_left fit]
  have count : width = 2*a.header.blocks*(a.header.d.choose 2)^a.n*selectorWidth a.n a.K a.h := by
    rw [show width = _ from strict_rowSelectorBits a.K a.h decl.1 p]
    simp [selectorWidth,VPVNP.MotifWidths.selectorBits,Selector]
  have prefixRead : Resident src m (l.view q) (xs.take width) := by
    simpa only [rawChunk,List.drop_zero,Nat.add_zero] using
      ((resident_views (power := a.powerBase) (n := a.n) read).congr same).chunk 0 width (Nat.zero_le _)
  obtain ⟨_,u,mu,_,_,stage,checker⟩ := CellDispatch.seq_split run
  obtain ⟨words,sourceKeep,regKeep,_,vertex,S,encoded,stored⟩ :=
    P.strictSide p high (xs.take width) owned same cursor prep (plen.trans count) prefixRead stage
  let v := a.checkAddresses
  have checked := (LocalRow.strictChecked_run pub mac u mu (v.layout a.header.d a.header.blocks a.b a.h)
    decl.1 p a.b a.h a.K a.s v.actual v.claimed S decl.2 words.loaded words.actual words.claimed words.table
    words.space rfl P.labelsFit P.packetFit P.capFit stored words.entry.zero words.entry.one
    words.entry.axis words.entry.left words.entry.right).sound checker
  have slen : (xs.drop width).length = subtotals itemRow (crossCount a.b a.s S) decl.1
      (Sym2.mk p.val.1 p.val.2) decl.1 := by
    apply Eq.trans _ (checked.1 decl.1).symm
    rw [List.length_drop,size]
    exact Nat.add_sub_cancel_left ..
  let suffix := (rowCrossEquiv a.b a.s S decl.1 p).symm ⟨xs.drop width,slen⟩
  let A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s :=
    ⟨decl.1,a.header.packetBase,a.singleBank,S,fun _ _ _ => false,rowSupply suffix,
      SingleRowData.extendSlots (rowSingleton suffix)⟩
  let sel := commonSelectors A.select A.axis p
  let cut := commonCrossings a.b A.axis p A.select A.supply (fun z => A.value z.1.val z.2)
  have co : cut = xs.drop width := by
    have val : (fun z : SingleSlot a.n a.header.d a.header.blocks (a.h*a.b) => A.value z.1.val z.2) = rowSingleton suffix :=
      funext (SingleRowData.extendSlots_apply _)
    dsimp only [cut]
    rw [val]
    exact commonCrossings_decode a.b a.s S decl.1 p ⟨xs.drop width,slen⟩
  have spelling : xs = sel++cut := by rw [co,show sel = xs.take width from encoded.symm,List.take_append_drop]
  have resident : Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) original (l.view q) (sel++cut) :=
    spelling ▸ read
  let out := a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q
  have before : a.vertexBase ≤ out := Nat.le_add_right ..
  have room := strict_prefix_room (l := l) P.capacity p high owned
  have seed : Seed A l a.powerBase pub original := ⟨P.seed.frame,P.seed.alphabet,P.seed.axis,P.seed.selectorCount,
    P.seed.loaded,P.seed.labels,P.seed.singles⟩
  have z := P.allocation
  have alloc : Allocation A l a.powerBase a.vertexBase a.publicBase w :=
    ⟨z.packets,z.singles,z.orderPackets,z.orderSingles,z.endFit,z.frame,z.header,z.declaration,z.owners,z.powers,z.views⟩
  have ready := strict_ready seed alloc p high r out cursor before room same prep
    (by simpa only [List.length_nil,Nat.add_zero] using Resident.slice [] sel cut (by simpa using resident))
    (Resident.slice sel cut [] (by simpa using resident))
  have sep (x : ℕ) (hx : x ∈ src) :
      x < out ∨ out+(2*a.header.blocks*(a.header.d.choose 2)^a.n)*(3*2^a.n) ≤ x := by
    rcases alloc.outside hx with low | above
    · have first : A.packetBase ≤ A.singleBase := (Nat.le_add_right ..).trans alloc.orderPackets
      have second : A.singleBase ≤ a.vertexBase := (Nat.le_add_right ..).trans alloc.orderSingles
      exact .inl (low.trans_le (first.trans (second.trans before)))
    · exact .inr (room.trans above)
  refine ⟨?_,fun x hx => (Fin.ext (checked.2.outside x (P.checkSafe x hx))).trans (sourceKeep x hx),?_,
    checked.2.cursor.trans ((congrArg Fin.val (regKeep 22 (by decide) (by decide))).trans prep.cursor),
    checked.2.bound.trans ((congrArg Fin.val (regKeep 23 (by decide) (by decide))).trans prep.bound)⟩
  · exact strictRole_return_cost (A.packet p high (l.view q) (l.crossing q)) (A.side a.powerBase l.header out) ready
      v.actual v.claimed decl.2 (P.image.transfer same) P.checker P.labelsFit P.packetFit P.capFit sep run
  · have restore : readings t 7 = readings u 7 := checked.2.vertex
    change readings t 7 = readings r 7+3*strictVertices a.n a.header.d a.header.blocks
    rw [restore,vertex,cursor]
    simp only [l,q,strictVertices,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

/-- A diagonal visit uses the real layout and private singleton choices. It has
no received selector or crossing input. -/
theorem rawDiagonalRole_cost (P : a.RawInputs frame team decl copies owner pub original) (g : Fin a.header.d) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    (∀ x ∈ source l a.powerBase a.n, m x = original x) →
    TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m) →
    Runs pub mac (diagonalRole a.n a.b a.h a.K a.s) r m es t mt →
    traceCost es ≤ physicalRoleTicks a.header.blocks a.b a.h a.K a.s decl.1 g g := by
  intro l same prep run
  let A := a.addressData decl.1 copies
  have before : a.vertexBase ≤ a.publicBase := (Nat.le_add_right ..).trans P.capacity
  have ready : DiagonalReady A l a.powerBase g pub r m := diagonal_ready P.seed P.allocation g r before same prep
  have fr : (pub 0).val = l.frame := P.seed.frame
  exact diagonalRole_return_cost (l := l) (pub := pub) (mac := mac) A a.powerBase a.checkAddresses.actual a.checkAddresses.claimed decl.2 g ready
    (by rw [fr]; exact frame_protected (A := A) (l := l) (power := a.powerBase)) (P.image.transfer same)
    P.checker P.labelsFit P.capFit run

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockReports

/-! # The clock of an arbitrary native report choice

The report input is measured before its private choices. Its count fields
occupy the public geometry array, its original sidecar descriptions are
delivered by the real incoming bits, and each expanded occurrence uses a
distinct original power slot. These same quantities charge every returning
choice of count and use bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM DiagonalTallyCellReports BorderVNP.Cube.TeamRowClock
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0459B (tapeOriginal)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0453 (tape_map)

private theorem bundleTicks_tape (l : ReportLayout) (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle)
    (q : LocalReportCursor) : bundleTicks l (tapeBundles a p bs) q=bundleTicks l bs q := by
  induction bs generalizing p q with
  | nil => rfl
  | cons b bs ih =>
    change 1+b.cost l q+bundleTicks l (tapeBundles a (p+b.useCount) bs) (q.advance b)=_
    rw [ih]
    rfl

private theorem bundleCursor_tape (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle) (q : ReportCursor) :
    (tapeBundles a p bs).foldl ReportCursor.afterBundle q=bs.foldl ReportCursor.afterBundle q := by
  induction bs generalizing p q with
  | nil => rfl
  | cons b bs ih => exact ih (p+b.useCount) (q.afterBundle b)

/-- Changing only the count and use bits leaves each native report loop's
instruction allowance unchanged, including its cursor for the next cell. -/
theorem cellTicks_tape {l : ReportLayout} (a : ℕ → Bool) (p : ℕ) (cs : List (ReportCell l)) (q : ReportCursor) :
    cellTicks (tapeCells a p cs) q=cellTicks cs q := by
  induction cs generalizing p q with
  | nil => rfl
  | cons c cs ih =>
    have after : (c.withTape a p).after q=c.after q := bundleCursor_tape ..
    have work : (c.withTape a p).work q=c.work q := by
      unfold ReportCell.work ReportCell.prefixCost
      simp only [ReportCell.bits_length,ReportCell.withTape_tailWidth]
      change _+(c.countFrame q).cost .count+bundleTicks l (tapeBundles a (p+l.gadgets*l.countWidth) c.bundles)
        (c.localStart q)+_+_ = _
      rw [bundleTicks_tape]
    simp only [tapeCells,cellTicks,work,after,ih]

/-- Every actual native report return fits the original report array's
instruction count, independent of the values read from its private tape. -/
theorem report_return_original {w description : ℕ} {l : ReportLayout} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s m} {cs : List (ReportCell l)} {q : ReportCursor}
    (seed : PreparedReportInput pub m cs q description) (x : Returns prepareCellReports pub mac s m) :
    traceCost x.val.1 ≤ prepareSetup.slots+cellTicks cs q+(writeFrame 32 60 61 35).slots := by
  let tape := (reportReturnEquiv seed mac s).symm x
  have bound := (reportReturnEquiv_spec seed mac s tape).2.1
  simpa only [tape,Equiv.apply_symm_apply,cellsOfTape,cellTicks_tape] using bound

/-- Charge the actual returning trace by the disjoint source description
bits, the true report-field capacities, and the individually indexed
original weighted uses. These source bounds hold before its tape is chosen. -/
theorem report_return_charge {A : Type} [Fintype A] {w C count p R H B X description : ℕ}
    {l : ReportLayout} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m}
    (owner : Fin C → ℕ) (team : ℕ) (order : Fin count ≃ {c : Fin C // owner c=team})
    (r : Fin C → ReportCell l) (recv : A → Fin C) (incoming : A → ℕ)
    (load : assignedSum (owner ∘ recv) team incoming ≤ X)
    (bundles : BitDelivery (fun j : (c : Fin C) × Fin (r c).bundles.length => j.1) (fun _ => description) recv incoming)
    (original : ((c : {c : Fin C // owner c=team}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B)
    (publicCounts : count*(l.gadgets+l.gadgets*l.countWidth) ≤ 2^p) (positive : 1 ≤ description)
    (q : ReportCursor) :
    let cs := List.ofFn (fun i => r (order i).val)
    PreparedReportInput pub m cs q description → ∀ x : Returns prepareCellReports pub mac s m,
    traceCost x.val.1 ≤ 54+79*count+105*2^p+516*X+131*(R*(H*B)) := by
  intro cs seed x
  let a : ℕ → Bool := fun _ => false
  have sized := original_team_le (tapeCells a 0 cs) q l.headers (readings m) (seed.inputs a)
  simp only [teamOriginal,tape_map a (fun c => originalFields c.bundles) (fun _ _ => tapeOriginal ..) cs 0,
    tape_map a (fun c => c.bundles.length) (fun _ _ => tapeBundles_length ..) cs 0] at sized
  change teamOriginal cs*(l.fieldWidth+1) ≤ 2*(description+1)*(cs.map (fun c => c.bundles.length)).sum at sized
  have del := (bundles.ordinal_load (fun c => (r c).bundles.length) description owner team).trans load
  have reindex := report_sum owner team order r (fun c => c.bundles.length)
  change (cs.map (fun c => c.bundles.length)).sum=assignedSum owner team (fun c => (r c).bundles.length) at reindex
  rw [←reindex] at del
  have one := Nat.le_mul_of_pos_left (cs.map (fun c => c.bundles.length)).sum positive
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at sized
  have originals : teamOriginal cs*(l.fieldWidth+1) ≤ 4*X := by omega
  have corr := report_sum owner team order r (fun c => weightedCopies c.bundles)
  change teamWeighted cs=_ at corr
  have powers := corr.trans_le (owned_use_le owner team (fun c => (r c).bundles) original)
  have seen := reportReturnEquiv_clock seed mac s ((reportReturnEquiv seed mac s).symm x)
  simp only [Equiv.apply_symm_apply,show cs.length=count from List.length_ofFn] at seen
  have digits : (105*l.gadgets+16*(l.gadgets*l.countWidth))*count ≤ 105*2^p := by
    apply le_trans _ (Nat.mul_le_mul_left 105 publicCounts)
    calc
      _ ≤ (105*(l.gadgets+l.gadgets*l.countWidth))*count := Nat.mul_le_mul_right count (by omega)
      _ = _ := by ring
  nlinarith only [seen,originals,powers,digits]

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedPhysicalCapacity

/-! # Capacity of the greedy teams with the actual public label and delivery arrays

The public label optimizer bounds the incoming group load of each physical
seven-word row. Its total width is bounded by the original compact processor
and live-field inventory. At the rounded paper dimensions, the native group
histogram fits a word and satisfies both actual checked limits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Crossing Physical MeanChoice LabelIndex TeamScales Filter RoutingISA VPVNP.BurstRAM

universe u v t

/-- Uniform eventual bounds for the true label-coded histogram on the actual
published directory. The second assertion uses the real unchecked schedule to
identify the arithmetic greedy loads and then proves both checks on them. -/
theorem PacketFormat.eventually_directory_capacity {F : Type u} [Field F] {n : ℕ} {η α ξ : ℝ}
    (p : PacketFormat F n η) (hη : 0 < η) (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (hα : 0 < α) (hξ : ξ < α/3) (hgap : 8*α*(n+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ {netDim : ℕ} {P : Type v} {bits : P → ℕ} {Cell : Type}
      [Fintype Cell] [DecidableEq Cell] {A : Type t} [Fintype A] (r w : ℕ) (l : GroupWeights.Layout) (teams : TeamNative.Layout)
      (blocks : ℕ) (dir : LabelIndex.Layout) (producer : Packing.Directory.Layout)
      (pp lp : ℕ → ℕ × ℕ) (head : ℕ) (initial : Memory w)
      (N : Network netDim P bits) (cell : N.Site → Cell) (recv : A → Cell) (size : A → ℕ)
      (cellNum : Cell ≃ Fin dir.cells) (edgeOrd : N.CrossingEdge cell ↪ Fin dir.cableCount)
      (dataOrd : A ↪ Fin dir.deliveryCount) (M : ℕ)
      (D : LengthDeclaration n l.groups) (select : Packet n l.groups blocks → Selector n p.K p.h)
      (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (regs : Bank w) (mem : Memory w),
      let old := readings (Packing.Directory.ISA.publish initial head dir.deliveries (producer.directory pp lp))
      let X := exterior ξ r k
      ∀ (ep : Endpoints dir old) (cells : l.cells = dir.cells) (hd : 0 < l.groups),
        RowPlacement (networkRows N cell recv size) (fromTables dir old ep) cellNum (edgeOrd.sumMap dataOrd) →
        PackedLabelBudget N cell recv size ((X*(teams.r+1) : ℕ) : ℝ) M (l.groups^(n+1)) →
        producer.teams = teams.r+1 → producer.processors = r → producer.literal = literal α k →
        0 < producer.fields → 0 < producer.block → producer.fields ≤ 2 →
        producer.entries*producer.description ≤ producer.teams*producer.processors*(producer.literal/2) →
        dir.deliveryCount = (producer.directory pp lp).length → head+9 < dir.deliveries →
        (∀ j : Fin (producer.directory pp lp).length, ∀ t ∈ (producer.directory pp lp)[j.val].words, t < 2^w) →
        1 ≤ r → (teams.r+1 : ℝ) ≤ (k : ℝ)^(2*α) → l.groups = alphabet α k →
        blocks = blocksFor (X*(teams.r+1) : ℕ) (p.h*p.b) (l.groups^(n+1)) →
        passesLengths p.b p.s select D →
        PhysicalImage l (readings mem) blocks p.b p.K p.h D (directoryLabel cells hd ep n)
          (directoryRecv cells ep) (fun j => (deliveryAt dir old j.val).2) →
        readings pub 0 = l.frame →
        (⟨teams.r+1,X,teams.totals⟩ : TeamBudget.Layout).Fits l.frame w →
        ((∑ j ∈ Finset.range l.groups, l.weight (readings mem) j) < 2^w → CheckedFrame l teams (readings mem) w X) →
        (∑ j ∈ Finset.range l.groups, l.weight (readings mem) j) < 2^w ∧
          LocalRow.capacities l teams X (readings mem) := by
  have gap : 8*α*((n+1 : ℕ) : ℝ) < 1-ξ := by simpa only [Nat.cast_add,Nat.cast_one] using hgap
  filter_upwards [p.eventually_budget_passes hη fixed hα hξ hgap,
    eventually_group_charge_room hα hξ (n+1) (p.h*p.b) p.expansion p.blockPositive gap] with k caps room
  intro netDim P bits Cell _ _ A _ r w l teams blocks dir producer pp lp head initial N cell recv size cellNum edgeOrd dataOrd M D select pub mac regs mem
    old X ep cells hd place labelBudget nteams proc lit fields block f2 tails count after fitted hr hR groups blockCount
    pass image base budgetFit mkFrame
  let widths := fun j : Fin dir.deliveryCount => (deliveryAt dir old j.val).2
  let label := directoryLabel cells hd ep n
  let dst := directoryRecv cells ep
  have balanced (u : Label (n+1) l.groups) :
      Balancing.load (Balancing.datum (fun j : Balancing.Bits widths => dst j.1) u) label ≤
      4*((X*(teams.r+1) : ℕ) : ℝ)/((l.groups^(n+1) : ℕ) : ℝ) :=
    directory_data_balanced N cell recv size cellNum place cells n hd labelBudget u
  have pos : 0 < producer.processors := proc ▸ hr
  have width := Packing.CableTriples.published_deliveryWidth_le dir initial producer pp lp head pos fields block f2 tails
    count after fitted
  have volume : (∑ j, widths j) ≤ 3*(teams.r+1)*r*literal α k := by
    simpa only [widths,old,nteams,proc,lit] using width
  obtain ⟨small,_,pad,charges⟩ := room r (teams.r+1) hr (by omega) (by exact_mod_cast hR)
  rw [← groups] at small pad
  rw [← blockCount] at pad
  have total := sum_jointCost_le_volume (label := label) (recv := dst) p.s select pass
    (X*(teams.r+1)) hd η hη.le fixed p.width p.selector
    (by simpa only [Nat.cast_add,Nat.cast_one] using small) pad (charges _ volume)
  have sumFits := histogram_sum_fits image total budgetFit
  have frame := mkFrame sumFits
  obtain ⟨_,_,_,_,_,result⟩ := run_schedule pub mac l teams regs mem base frame.fields frame.setup frame.fits frame.allocated
    frame.frameFit frame.frame frame.groups frame.weights frame.keepAssign sumFits
  exact ⟨sumFits,(result.passes_iff X).mp (caps r l teams blocks (readings mem) _ (Fin dir.deliveryCount)
    D select label dst widths hr hR groups blockCount result image pass balanced volume)⟩

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end
