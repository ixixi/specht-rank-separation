module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0440B
public import OAI.Computability.BorderVNP.PlaneProof.S0319
public import OAI.Computability.BorderVNP.PlaneProof.S0339
public import OAI.Computability.BorderVNP.PlaneProof.S0439
public import OAI.Computability.BorderVNP.PlaneProof.S0401B
public import OAI.Computability.BorderVNP.PlaneProof.S0219
public import OAI.Computability.BorderVNP.PlaneProof.S0438B
public import OAI.Computability.BorderVNP.PlaneProof.S0413
public import OAI.Computability.BorderVNP.PlaneProof.S0366
public import OAI.Computability.BorderVNP.PlaneProof.S0426B
public import OAI.Computability.BorderVNP.PlaneProof.S0413B
public import OAI.Computability.BorderVNP.PlaneProof.S0377
public import OAI.Computability.BorderVNP.PlaneProof.S0345
public import OAI.Computability.BorderVNP.PlaneProof.S0383

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputsDirectory

/-! # Recovering the scanner input from the actual grouped directory and owned-row producers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open RoutingISA Packing.BundleDirectory DiagonalTallyAllocation
open TypedTaskBuilder

variable (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout) (l : ReportLayout)
    (owner : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)

/-- The marker-free public directory physically produced by stable grouping. -/
def grouped (m : ℕ → ℕ) :=
  d.image (groups owner fun j => (source j).header) m d.cells

/-- True private-assignment and receiving-bank bases are the same operands consumed
by the six-word native row producer, with the original sites in stable source order. -/
def directoryCell (mem : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool) (c : ℕ) : ReportCell l :=
  ⟨c,mem (rows.banks+2*c+1),mem (rows.offsets+2*rows.cables+c),mem (rows.live+2*rows.ports+c),
    «prefix» (groups owner fun j => (source j).header) c,(sourceRows owner c).map source,counts c⟩

/-- Compact traversal in the exact owned ordinal order published to frame slot 90. -/
noncomputable def directoryCells (mem : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool) :=
  List.ofFn fun i : Fin (rows.before mem rows.cells) =>
    directoryCell d rows l owner source mem counts (globalCell rows.toLayout mem i.val)

private theorem sixRows {α : Type*} (mem : ℕ → ℕ) (field : α → List ℕ) (fixed : ∀ a, (field a).length=6)
    (xs : List α) (base : ℕ) (atRow : ∀ i : Fin xs.length, CellPacket.WordsAt mem (base+6*i.val) (field xs[i.val])) :
    CellPacket.WordsAt mem base (xs.flatMap field) := by
  induction xs generalizing base with
  | nil => intro i; exact i.elim0
  | cons x xs ih =>
    have hx : CellPacket.WordsAt mem base (field x) := by simpa using atRow ⟨0,by simp⟩
    have tail := ih (base+6) (fun i => by
      have hh := atRow ⟨i.val+1,by simp⟩
      simpa [Nat.mul_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh)
    simp only [List.flatMap_cons]
    intro i
    by_cases before : i.val < (field x).length
    · rw [List.getElem_append_left before]
      exact hx ⟨i.val,before⟩
    · rw [List.getElem_append_right (Nat.le_of_not_gt before)]
      have hi := i.isLt
      simp only [List.length_append] at hi
      let j : Fin (xs.flatMap field).length := ⟨i.val-(field x).length,by omega⟩
      have addr : base+i.val=base+6+j.val := by dsimp [j]; have := fixed x; omega
      rw [addr]
      exact tail j

/-- The ABI and both independently produced tables use the allocated addresses. -/
structure Bindings (pre : BeforeTasks) (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout)
    (l : ReportLayout) : Prop where
  cells : rows.cells=d.cells
  cellLimit : d.cells ≤ pre.bound.cells
  bundleLimit : d.bundles ≤ pre.bound.bundles
  ranges : d.ranges=pre.ranges
  output : d.output=pre.bundleTable
  scannerRanges : rows.ranges=d.ranges
  frame : rows.frame=l.frame
  four : rows.four=pre.four
  six : rows.six=pre.six

private theorem published_read (r : CellControlRows.Layout) (m : ℕ → ℕ) (a : ℕ)
    (h : ¬r.outputs a) : r.published m a=m a := by
  have ne : a≠r.frame+90 := fun he => h (.inr (.inr he))
  rw [CellControlRows.Layout.published,Function.update_of_ne ne,CellControlRows.image_outside _ _ le_rfl h]

private theorem imageRows {pre : BeforeTasks} (bind : Bindings pre d rows l) {w : ℕ} (room : rows.Room w)
    (m : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool) (head : l.headers=pre.six) :
    let mem := grouped d owner source m
    CellPacket.WordsAt (rows.published mem) l.headers ((directoryCells d rows l owner source mem counts).flatMap
      ReportCell.headerWords) := by
  intro mem
  apply sixRows _ _ (fun _ => rfl)
  intro j
  have hj : j.val < rows.before mem rows.cells := by simpa [directoryCells] using j.isLt
  let n := globalCell rows.toLayout mem j.val
  have hn : n < d.cells := bind.cells ▸ (global_spec rows.toLayout mem hj).1
  let g := groups owner fun i => (source i).header
  have sep : apart d.ranges (2*d.cells) d.output (6*d.bundles) := Or.inl (by
    rw [bind.ranges,bind.output,BeforeTasks.bundleTable]; have := bind.cellLimit; omega)
  have ⟨range,_⟩ := d.image_cell g m (prefix_groups ..) sep d.cells le_rfl n hn
  have first : mem (d.ranges+2*n)=«prefix» g n := by simpa [mem,grouped,g] using range ⟨0,by simp⟩
  have past : mem (d.ranges+2*n+1)=«prefix» g (n+1) := by simpa [mem,grouped,g] using range ⟨1,by simp⟩
  have header := (CellControlRows.published_rows rows mem room hj).1
  change CellPacket.WordsAt (rows.published mem) (rows.six+6*j.val) (rows.rowSix mem n) at header
  rw [bind.six,←head] at header
  simp only [directoryCells,List.getElem_ofFn]
  change CellPacket.WordsAt (rows.published mem) (l.headers+6*j.val) (directoryCell d rows l owner source mem counts n).headerWords
  simpa only [CellControlRows.Layout.rowSix,bind.scannerRanges,first,past,prefix_succ,g,groups,
    List.length_map,ReportCell.headerWords,directoryCell] using header

private theorem data_banks {pre : BeforeTasks} (bind : Bindings pre d rows l) :
    rows.four+4*rows.cells ≤ d.output ∧ rows.six+6*rows.cells ≤ d.output ∧
      pre.start ≤ rows.four ∧ pre.start ≤ rows.six ∧ pre.start ≤ d.ranges ∧ pre.start ≤ d.output := by
  have n := bind.cellLimit
  simp only [bind.four,bind.six,bind.cells,bind.output,bind.ranges,BeforeTasks.bundleTable,BeforeTasks.ranges,
    BeforeTasks.six,BeforeTasks.four,BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]
  omega

/-- The original physical input obtained by composing the two directory producers. -/
structure InputData {l : ReportLayout} (cs : List (ReportCell l)) (w description bundleLimit : ℕ)
    (m : ℕ → ℕ) : Prop where
  controls : l.ScannerControls m
  headers : CellPacket.WordsAt m l.headers (cs.flatMap ReportCell.headerWords)
  received : ∀ c ∈ cs, c.Received w description m
  ranges : ∀ c ∈ cs, c.first+c.bundles.length ≤ bundleLimit

/-- The chronological pre-task scanner inputs follow from the actual marker-free sort output,
independent owned-row publisher, and the one-copy private strings in the incoming banks.
The two producers can execute before the scanner without invalidating the opaque payload. -/
theorem physicalInput_owned {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {q : ReportCursor}
    (bind : Bindings pre d rows l) (w description : ℕ) (m : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (rowRoom : rows.Room w) (ctl : l.ScannerControls m) (controlBefore : l.control+28 ≤ banks.bankStart)
    (ctlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (receipt : ∀ j, (∃ c∈directoryCells d rows l owner source (grouped d owner source m) counts, (owner j).val=c.number) →
      (source j).delivered l description m ∧ (source j).SiteRoom l w description) :
    let mem := grouped d owner source m
    let cs := directoryCells d rows l owner source mem counts
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
      InputData cs w description pre.bound.bundles (rows.published mem) := by
  intro mem cs alloc slots
  let g := groups owner fun j => (source j).header
  have cuts := data_banks d rows l bind
  have before := alloc.bankBefore
  have frame := alloc.frameBefore
  have unchanged (a : ℕ) (lo : a<pre.start) (ne : a≠l.frame+90) : rows.published mem a=m a := by
    rw [published_read _ _ _ (by simp only [CellControlRows.Layout.outputs,bind.frame]; omega)]
    exact d.image_outside g m d.cells a (.inl (by omega)) (.inl (by omega))
  have cword (j : ℕ) (hj : j<28) := unchanged (l.control+j) (by omega) (by omega)
  have controls : l.ScannerControls (rows.published mem) :=
    ⟨(cword 12 (by decide)).trans ctl.supplement,(cword 13 (by decide)).trans ctl.stride,
      (cword 14 (by decide)).trans ctl.counters,(cword 7 (by decide)).trans ctl.widths⟩
  have canonical (c : ReportCell l) (hc : c∈cs) :
      c=directoryCell d rows l owner source mem counts c.number ∧ c.number<d.cells := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact ⟨rfl,bind.cells ▸ (global_spec rows.toLayout mem i.isLt).1⟩
  refine ⟨controls,imageRows d rows l owner source bind rowRoom m counts alloc.headers,?_,?_⟩
  · intro c hc
    obtain ⟨real,hn⟩ := canonical c hc
    have first : c.first=«prefix» g c.number := congrArg ReportCell.first real
    have bundles : c.bundles=(sourceRows owner c.number).map source := congrArg ReportCell.bundles real
    have sep : apart d.ranges (2*d.cells) d.output (6*d.bundles) := Or.inl (by
      rw [bind.ranges,bind.output,BeforeTasks.bundleTable]; have := bind.cellLimit; omega)
    obtain ⟨_,row⟩ := d.image_cell g m (prefix_groups ..) sep d.cells le_rfl c.number hn
    constructor
    · rw [first,bundles,alloc.table,←bind.output]
      have same : ((sourceRows owner c.number).map source).flatMap (fun b => b.header.words)=cellWords g c.number := by
        simp [cellWords,g,groups,List.flatMap_map]
      rw [same]
      intro j
      rw [published_read _ _ _ (by
        have fr := rowRoom.outputApart.2.1
        simp only [CellControlRows.Layout.outputs]; omega)]
      exact row j
    · intro b hb
      have bounds := slots c hc b hb
      have cb := (alloc.receiving c hc).1
      have num : c.number < banks.cells := alloc.bankNumber c hc
      have stop := Nat.mul_le_mul_right banks.stride num
      rw [Nat.succ_mul] at stop
      rw [bundles,List.mem_map] at hb
      obtain ⟨i,hit,rfl⟩ := hb
      obtain ⟨raw,fit⟩ := receipt i ⟨c,hc,mem_sourceRows.mp hit⟩
      refine ⟨?_,fit⟩
      intro j
      rw [unchanged _ ?_ ?_]
      · exact raw j
      all_goals simp only [cb,CellBanks.Layout.bank] at bounds
      all_goals have := j.isLt
      all_goals omega
  · intro c hc
    obtain ⟨real,hn⟩ := canonical c hc
    have first : c.first=«prefix» g c.number := congrArg ReportCell.first real
    have bundles : c.bundles=(sourceRows owner c.number).map source := congrArg ReportCell.bundles real
    rw [first,bundles,List.length_map]
    have len : (sourceRows owner c.number).length=(g c.number).length := by simp [g,groups]
    rw [len,←prefix_succ]
    exact (prefix_mono g hn).trans ((prefix_groups ..).le.trans bind.bundleLimit)

/-- The same report inputs are available when all original bundle words are resident. -/
theorem physicalInput {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {q : ReportCursor}
    (bind : Bindings pre d rows l) (w description : ℕ) (m : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (rowRoom : rows.Room w) (ctl : l.ScannerControls m) (controlBefore : l.control+28 ≤ banks.bankStart)
    (ctlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (receipt : ∀ j, (source j).delivered l description m ∧ (source j).SiteRoom l w description) :
    let mem := grouped d owner source m
    let cs := directoryCells d rows l owner source mem counts
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
      InputData cs w description pre.bound.bundles (rows.published mem) :=
  physicalInput_owned d rows l owner source bind w description m counts rowRoom ctl controlBefore ctlFrame (fun j _ => receipt j)

/-- The chronological pre-task scanner inputs follow from the actual marker-free sort output,
independent owned-row publisher, and the one-copy private strings in the incoming banks.
The two producers can execute before the scanner without invalidating the opaque payload. -/
theorem cellInputs {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {q : ReportCursor}
    (bind : Bindings pre d rows l) (w description : ℕ) (m : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (rowRoom : rows.Room w) (ctl : l.ScannerControls m) (controlBefore : l.control+28 ≤ banks.bankStart)
    (ctlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (receipt : ∀ j, (source j).delivered l description m ∧ (source j).SiteRoom l w description)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets < 2^w) (space : post.fresh < 2^w) :
    let mem := grouped d owner source m
    let cs := directoryCells d rows l owner source mem counts
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
      (∀ c ∈ cs, c.privateWires+c.supplied+c.tailWidth < 2^w) →
      DiagonalTallyCellReports.cellInputs w description cs q l.headers (rows.published mem) := by
  intro mem cs alloc slots privateEnd
  have data := physicalInput d rows l owner source bind w description m counts rowRoom ctl controlBefore
    ctlFrame receipt alloc slots
  exact alloc.cellInputs w description (rows.published mem) data.controls data.headers data.received
    slots controlBefore data.ranges privateEnd width coords space

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalBoxWordFits

/-! # Numerical literals of the signed processor's public terminal boxes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Cover BorderVNP.Epoch Shortening Packing Packing.Inherited CellSparse
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open CellPacketGeometry CellPacketGeometry.SiteWords
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {start T : ℕ}
    (dir : Directory.Layout) (count : dir.entries=(fan S)^T*dir.sites) (number : e.Entry → ℕ)
    (pos : 0<(SelectedSchedule.boundaryShape S start T).sites)

/-- All publicly emitted scalar words fit. The only field-dependent entries
are the actual numerical identifiers of paid factors. Opaque original boxes
contribute no public data. -/
theorem scheduledBoxes_literal_words {w : ℕ} (known : BoxRoster.paidWordLimit e < 2^w)
    (three : 3 < 2^w) (ids : ∀ t, number t < 2^w)
    (i : Fin (SelectedSchedule.boundaryShape S start T).sites) :
    ∀ n ∈ boxWords (scheduledBoxes dir count number pos i), n < 2^w := by
  apply known_words_fit _ (bound := 2^w-1) (by omega) three
  intro fs member
  rcases scheduledBoxes_cases dir count number pos i with hx | ⟨a,v,hx⟩ | ⟨j,hx⟩
  · simp [hx] at member
  · rw [hx,List.mem_singleton,Sum.inl.injEq] at member
    subst fs
    refine ⟨by simp; omega,?_⟩
    intro f hf
    rw [List.mem_singleton] at hf
    subst f
    have h := (Finset.le_sup (s := Finset.univ)
      (f := fun z : (e.net a).Site => (3+PaidBox.arity e a z+2^PaidBox.arity e a z)+1)
      (Finset.mem_univ v)).trans (Finset.le_sup (s := Finset.univ) (f := fun b : Fin e.count =>
        Finset.univ.sup fun z : (e.net b).Site => (3+PaidBox.arity e b z+2^PaidBox.arity e b z)+1)
        (Finset.mem_univ a))
    change 3+PaidBox.arity e a v+2^PaidBox.arity e a v+1 ≤ BoxRoster.paidWordLimit e at h
    let arity := PaidBox.arity e a v
    have hdim : arity ≤ 3+arity+2^arity+1 :=
      ((Nat.le_add_left arity 3).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
    have hsize : 2^arity ≤ 3+arity+2^arity+1 := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
    have limit : BoxRoster.paidWordLimit e ≤ 2^w-1 := by omega
    exact BankCharges.paid_factorFields e number a v _ ((hdim.trans h).trans limit) ((hsize.trans h).trans limit)
      (fun t => by have := ids t; omega)
  · simp [hx] at member

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedSewnWidth

/-! # The signed shortening processor fits the cube's full crossing budget

Each paired interval is one cable. Counting its two incidences gives twice its width,
so the complete exterior adds at most half the total per-team exterior allowance.
The reduced-cell crossings of the internal network are exactly the active terminal
width measured along the same compiled history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Shortening Adaptive Packing PhysicalEpochs DeckGrid
open Diagonal Diagonal.ExternalSew TeamContraction TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {n r d T copies headerFactor Q R ell : ℕ}
local notation "axes" => Fintype.card (Cube D)
local notation "seedBits" => fun _ : Fin (GridHosts.tileCount axes d) => copies*GridHosts.inputBlockWidth r n axes d
local notation "admit" => Boundary.Good (S := S) (start := d+1) (bits := seedBits)
  (shape := boundaryShape S (d+1)) (w := 60*logWidth r n) (boundaryBudget S (initialMass (D := D) n r d copies headerFactor))

namespace SeedPlan

variable (plan : SeedPlan S n r d T copies headerFactor Q)

/-- Widths of both the actual flattened and the sewn terminal at the exact signed seed state.
The public words, factor tables, admissibility witness and selected history may all vary. -/
def SewnWidths (count : (fan S)^T*copies = R+1) (ell X : ℕ) (δ : ℝ) : Prop :=
  ∀ {t pins inner : ℕ} {Edge : Type} (G : Wiring R r t pins ell inner n Edge)
    (order : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2)))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (table : (seedBundle G axes d order pos copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0 → Bool)
    (ready : admit 0 (Boundary.seedState S G d order pos copies table words)),
    let bottom : Admissible admit 0 := ⟨_,ready⟩
    let M := plan.compiled.machine
    ∀ q : (packHistory bottom M.epoch T).Index,
    let state := ((packHistory bottom M.epoch T).term q).val
    let cell (v : state.pack.layout.Site) := reduceMove (depth S (d+1) T) (state.route.origin v)
    let sewn := enrichedSewnLayout G axes d order pos count M bottom rfl q
    (intercellWidth (flattenPack T state.pack).layout cell : ℝ) ≤ δ*(R+1:ℕ)*X ∧
      (intercellWidth sewn cell : ℝ) ≤ (δ+1/2)*(R+1:ℕ)*X ∧
      (δ ≤ 1/2 → intercellWidth sewn cell ≤ (R+1)*X)

/-- The total prewiring bound, the true initial cover and the scalar decay estimate pay
for all crossing widths on every history of this signed plan. -/
theorem sewnWidths_of_decay {τ δ : ℝ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hc : 0 < copies) (hτ : 0 ≤ τ)
    (count : (fan S)^T*copies = R+1) (X : ℕ) (linkFit : r*R*ell ≤ X)
    (parse : (batchVolume n r:ℝ) ≤ volume τ r n)
    (site : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*(n:ℝ)^(9/10:ℝ))
    (decay : let A := ((1+2*S.weight)*Fintype.card (Direction axes)*(96*(4*axes+1)+1):ℝ)
      A*volume τ r n*(logWidth r n:ℝ)^3/2^T + 2*S.error*r*(n:ℝ)^(9/10:ℝ) ≤ δ*X) :
    plan.SewnWidths count ell X δ := by
  intro t pins inner Edge G order pos table words ready bottom M q state cell sewn
  let L := (flattenPack T state.pack).layout
  have seed := Boundary.seed_exactCrossings S G order pos copies table
  have raw := plan.compiled.history_intercellWidth bottom seed T q
  have start := Boundary.seed_initialPotential S G order pos copies hn hr hc hτ site parse table
  have cap := M.normalizedPotential bottom hc T q
  have measured : state.route.nonlocalWidth ≤ state.route.potential S.weight :=
    le_add_of_nonneg_right (mul_nonneg S.weight_pos.le state.route.nonneg_width_concentration.2)
  have inside : state.route.nonlocalWidth / ((copies:ℝ)*(fan S:ℝ)^T) ≤ δ*X := by
    apply (div_le_div_of_nonneg_right measured (by positivity)).trans (cap.trans _)
    apply le_trans _ decay
    refine add_le_add (div_le_div_of_nonneg_right start (by positivity)) ?_
    have h := mul_le_mul_of_nonneg_left site (show 0 ≤ 2*S.error by linarith [S.error_pos])
    simpa only [mul_assoc] using h
  have denom : (copies:ℝ)*(fan S:ℝ)^T = (R+1:ℕ) := by exact_mod_cast (Nat.mul_comm copies ((fan S)^T)).trans count
  rw [denom] at inside
  have before : (intercellWidth L cell : ℝ) ≤ δ*(R+1:ℕ)*X := by
    calc
      _ = state.route.nonlocalWidth := raw
      _ ≤ δ*X*(R+1:ℕ) := (div_le_iff₀ (by positivity)).mp inside
      _ = _ := by ring
  let hosts := enrichedBlockHosts G axes d order pos count M bottom rfl q
  let w := G.program.length+t
  let g := GridHosts.inputBlockWidth r n axes d
  have total : 2*(∑ c : Cables R r w ell g, cableWidth c) = (R+1)*(r*R*ell) :=
    twice_physical_width (R := R) (r := r) w (2*w+R*ell) ell g
  have twice : 2*intercellWidth sewn cell ≤ 2*intercellWidth L cell+(R+1)*X := by
    have physical : intercellWidth sewn cell ≤ intercellWidth L cell+∑ c : Cables R r w ell g, cableWidth c :=
      hosts.bundle.intercell_le cell
    have ext := Nat.mul_le_mul_left (R+1) linkFit
    omega
  have final : (intercellWidth sewn cell:ℝ) ≤ (δ+1/2)*(R+1:ℕ)*X := by
    have cap' := (Nat.cast_le (α := ℝ)).mpr twice
    push_cast at cap' before ⊢
    linarith only [cap',before]
  refine ⟨before,final,fun hd => ?_⟩
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  exact final.trans (by
    calc
      _ ≤ (1:ℝ)*(R+1:ℕ)*X := by gcongr; linarith
      _ = _ := by rw [one_mul])

end SeedPlan
end PackedHistoryCircuit.Normalized.SelectedSchedule

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Shortening Packing DeckGrid TeamScales Filter ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {scales : EpochScales S a extra}

/-- Every signed processor plan at the joint schedule's already chosen length has the full
cube crossing budget. The threshold precedes the private verifier, its table, and the native
histogram. Taking δ at most one half gives the integral allowance without an additional factor. -/
theorem JointSchedule.eventually_signedSewnWidths (b : JointSchedule.{u} scales E deg Q A B j) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
    let r := stretch b.ρ n
    let d := CoverScale.initialDepth (Cube D) r n-1
    let T := epochs scales.τ n
    let copies := TeamScales.width n scales.α
    let R := b.physical.teamsPred n
    ∀ header work : ℕ, ∀ plan : SeedPlan S n r d T copies header work,
      ∃ count : (fan S)^T*copies = R+1,
        plan.SewnWidths count (b.physical.link n) (exterior ((scales.τ:ℝ)/5) r n) δ := by
  have tau : 0 < (scales.τ:ℝ) := by exact_mod_cast scales.tau_pos
  let axes := Fintype.card (Cube D)
  let C := ((1+2*S.weight)*Fintype.card (Direction axes)*(96*(4*axes+1)+1):ℝ)
  have hC : 0 ≤ C := by
    have hw : 0 ≤ 1+2*S.weight := by linarith [S.weight_pos]
    dsimp only [C]
    positivity
  have ht : (scales.τ:ℝ) < 1/2 := by linarith [scales.alpha_small,scales.tau_small]
  filter_upwards [b.eventually_lengths 0,Boundary.eventually_seed_decay tau ht C S.error δ hC hδ,
    eventually_ge_atTop 1] with n length decay hn
  intro r d T copies R header work plan
  have hr : 1 ≤ r := stretch_one ..
  have count : (fan S)^T*copies = R+1 := (Nat.mul_comm ..).trans (b.sizes hn).1.symm
  have linkFit : r*R*b.physical.link n ≤ exterior ((scales.τ:ℝ)/5) r n := by
    rw [(b.sizes hn).2.1,← (b.sizes hn).1]
    exact physical_exterior_le _ R r n
  have hd : d+1 = CoverScale.initialDepth (Cube D) r n := by
    have pos : 1 ≤ CoverScale.initialDepth (Cube D) r n := Nat.succ_pos _
    dsimp only [d]
    omega
  have copies_pos : 0 < copies := by
    by_contra! hc
    simp [Nat.eq_zero_of_le_zero hc] at count
  refine ⟨count,plan.sewnWidths_of_decay hn hr copies_pos tau.le count _ linkFit length.parse ?_
    (decay r hr length.parse)⟩
  rw [hd]
  exact length.cover.2.2.2.1

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedDemandPacket

/-! # A single signed packet family on the public evaluator histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing PhysicalEpochs DeckGrid
open Diagonal Diagonal.CellEntries Diagonal.ExternalSew TeamContraction TeamScales Filter EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP RoutingOutputs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {n r d T copies header work R ell : ℕ}
    (plan : SeedPlan S n r d T copies header work)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "block" => GridHosts.inputBlockWidth r n axes d
local notation "mass" => initialMass (D := D) n r d copies header
local notation "admit" => Boundary.Good (S:=S) (start:=d+1)
  (bits:= fun _ : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) => copies*GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
  (shape:=boundaryShape S (d+1)) (w:=60*logWidth r n) (boundaryBudget S mass)
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget cap)

/-- For each native profile, the physical row table determines the label
scan input and the width of every individual charged row before any pin bits. -/
def SignedLabelRows (count : (fan S)^T*copies = R+1) (ell a : ℕ) (α ξ : ℝ) : Prop :=
  ∀ {t pins inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r t pins ell inner n Edge),
  G.program.length+t = literal α n →
  ∀ (order : Fin tiles ≃ (Fin axes → Deck (d+2)))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {st : Fin g} (W : WiredWitness G len D axes d order st)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G axes d order pos copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0 → Bool)
    (ready : admit 0 (Boundary.seedState S G d order pos copies table words)),
    let dir := freeDirectory R r (G.program.length+t) ell tiles block ((fan S)^T*tiles) desc
    ∃ bounds : dir.DestinationBounds,
    let bottom : Admissible admit 0 := ⟨_,ready⟩
    let M := plan.compiled.machine
    ∀ (q : (packHistory bottom M.epoch T).Index) {cells : ℕ}
      (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells),
      let state := ((packHistory bottom M.epoch T).term q).val
      let N := enrichedSewnLayout G axes d order pos count M bottom rfl q
      let cell (v : N.Site) := number (reduceMove (depth S (d+1) T) (state.route.origin v))
      let old := originalDescriptionRows M bottom q dir rfl order
      let live := (Equiv.refl (FreeBlock R tiles)).toEmbedding
      ∀ {ce cp : ℕ} (edge : N.Edge ↪ Fin ce) (port : FreeBlock R tiles ↪ Fin cp) (gap : ℕ),
        let list := NativeDemands.rows N cell edge port dir old live gap
        let recv := NativeDemands.receiver N cell edge port dir old live gap bounds
        BorderVNP.Cube.Physical.PackedLabelBudget N cell recv (fun i : Fin list.length => list[i.val].width)
          ((R+1)*exterior ξ r n : ℕ) (TeamScales.width n (1/4)) (BorderVNP.Cube.labelCount α a n)


variable (count : (fan S)^T*copies = R+1)
    {time pins inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins ell inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {st : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order st)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order pos copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0 → Bool)
local notation "initialState" => Boundary.seedState S G d order pos copies table words
variable (ready : Boundary.Good (S:=S) (start:=d+1)
    (bits:=fun _ : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) =>
      copies*GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
    (shape:=boundaryShape S (d+1)) (w:=60*logWidth r n)
    (boundaryBudget S (initialMass (D:=D) n r d copies header)) 0
    (Boundary.seedState S G d order pos copies table words))
local notation "bottom" => (Subtype.mk initialState ready : Admissible admit 0)
local notation "M" => plan.compiled.machine
local notation "dir" => freeDirectory R r (G.program.length+time) ell tiles block ((fan S)^T*tiles) desc

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count ell (cube.pred+1) α ξ) (lit : G.program.length+time = literal α n)
    (hd : 0 < BorderVNP.Cube.alphabet α n)
    (hp : (fieldSewParams G (Fintype.card (Cube D)) d).Valid)
    {cells : ℕ} (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ)
local notation3 (prettyPrint := false) "validRows" => calibrated G lit order pos W tag sites edges ports table words ready
local notation3 (prettyPrint := false) "net" q => enrichedSewnLayout G axes d order pos count M bottom rfl q

/-- The one packet family indexed only by the native public history. On
each history the real geometry assigns the final cells, sorted sparse cable
addresses, immutable description receivers, and native first-minimum teams. -/
noncomputable def signedPackets (q : (packHistory bottom (M).epoch T).Index) :
    PacketPlacement (Port (fan S) (Fin copies × Unit) T) cube.pred (BorderVNP.Cube.alphabet α n)
      cube.b cube.h cube.copies (net q) := by
  let a := ((packHistory bottom (M).epoch T).term q).val
  let cell := fun v : (net q).Site => number (reduceMove (depth S (d+1) T) (a.route.origin v))
  let edge := FieldExport.mergedEdges (fieldSewParams G axes d) hp a.rows.edge
  let port : FreeBlock R tiles ↪ Fin ((R+1)*tiles) := finProdFinEquiv.toEmbedding
  let old := originalDescriptionRows M bottom q dir rfl order
  let live := (Equiv.refl (FreeBlock R tiles)).toEmbedding
  let bounds := (validRows).choose
  have bud := (validRows).choose_spec q number edge port gap
  exact RoutingOutputs.NativeDemands.packet (net q) cell edge port dir old live gap bounds cube
    (SewnTape.teamNumber (fan S) T copies R count).symm hd bud

/-- The common packet count on every signed history uses exactly the fixed
team exterior volume, including when an individual selector has zero weight. -/
theorem signedPackets_blocks (q : (packHistory bottom (M).epoch T).Index) :
    (plan.signedPackets count G order pos W tag sites edges ports table words ready cube α ξ calibrated lit
      hd hp number gap q).blocks =
      BorderVNP.Cube.Physical.blocksFor ((R+1)*exterior ξ r n : ℕ) (cube.h*cube.b)
        ((BorderVNP.Cube.alphabet α n)^(cube.pred+1)) := rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
