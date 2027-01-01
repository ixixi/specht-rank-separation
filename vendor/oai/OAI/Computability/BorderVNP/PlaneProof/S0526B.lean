module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0521
public import OAI.Computability.BorderVNP.PlaneProof.S0415B
public import OAI.Computability.BorderVNP.PlaneProof.S0339
public import OAI.Computability.BorderVNP.PlaneProof.S0484B
public import OAI.Computability.BorderVNP.PlaneProof.S0510B
public import OAI.Computability.BorderVNP.PlaneProof.S0520B
public import OAI.Computability.BorderVNP.PlaneProof.S0324
public import OAI.Computability.BorderVNP.PlaneProof.S0477B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedBuilderMergeFields

/-! # Reading the original and supplemental packets on a real signed builder return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube DiagonalTallyCellReports DiagonalTallyAllocation CellPacket CellSparse
open CellSparse.Packet CellSparse.Packet.Source CellPacket.Supplement.Batch CellPacketGeometry.History.Native

variable {w : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : FragmentRows.SparseEmission a f orig fit cells) (l : TypedTaskBuilder.Layout) (next : Memory w)
    (image : readings next=l.published (readings e.output))
    (calls : a.fragments.start≤l.calls) (tasks : a.fragments.start≤l.tasks)

include image calls tasks in
/-- The two stable fragment passes and compact task publisher retain each
original word below the fragment reservation, outside their two control stores. -/
theorem signedBuilder_original {addr : ℕ} (low : addr < a.fragments.start) (root : addr ≠ l.frame+90)
    (control : addr ≠ f.control+29) : readings next addr = readings orig addr := by
  rw [image,task_published_outside]
  · exact e.original addr control (Or.inl low)
  · rintro (h|⟨c,_,rfl⟩|h)
    · omega
    · change l.calls+3*c < a.fragments.start at low
      omega
    · exact root h

/-- The canonical descriptors, public geometry words and delivered opaque
strings survive the fragment emitter, stable bucket, and compact builder.
The final four-word source and the original seven-word row refer to the
same sampled report cursor. -/
theorem signedBuilder_mergeFields {Site : Type} {description : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m} {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {cursor : ReportCursor}
    (allocation : ReportAllocation a.before a.after banks rl reports cursor)
    (seed : PreparedReportInput pub m reports cursor description)
    (r : Returns prepareCellReports pub mac s m) (j : Fin reports.length)
    {fit₀ : f.Fits w (readings r.val.2.2)} (emitted : FragmentRows.SparseEmission a f r.val.2.2 fit₀ cells)
    (built : readings next=l.published (readings emitted.output))
    (lowFrame : l.frame+112≤a.fragments.limit) (lowControl : f.control+37≤a.fragments.limit)
    (high : a.before.limit≤l.calls ∧ a.before.limit≤l.tasks)
    {table four i endAddr : ℕ} (o : Owned Site) (geo : CellMemory o.placed o.geometry endAddr (readings r.val.2.2))
    (row : o.typed.Stored next table i)
    (controls : WordsAt (readings next) (four+4*i) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords])
    (prefixEnd : o.placed.descriptorBase+(CellPacket.descriptors (Supplement.prefixChunks o.placed)).length=o.layout.tail)
    (pubLow pubHigh : ℕ)
    (range : pubHigh≤a.fragments.start ∧ (l.frame+90<pubLow ∨ pubHigh≤l.frame+90) ∧
      (f.control+29<pubLow ∨ pubHigh≤f.control+29))
    (desc : pubLow≤o.placed.descriptorBase ∧ endAddr≤pubHigh)
    (words : pubLow≤o.placed.publicBase ∧ o.placed.publicBase+((Supplement.prefixParts o.placed).flatMap Part.publicBuffer).length ≤ pubHigh)
    (geom : pubLow≤o.geometry ∧ o.geometry+(fieldList record o.placed.rows++fieldList vector o.placed.reports).length≤pubHigh)
    (delivered : ∀ j, Part.original j∈Supplement.prefixParts o.placed →
      Delivered (description:=description) (readings r.val.2.2) (o.placed.slot j) o.placed.headerWidth (o.placed.factors j))
    (slot : ∀ j, Part.original j∈Supplement.prefixParts o.placed →
      let addr := o.placed.slot j
      addr+description≤a.fragments.start ∧ (l.frame+90<addr ∨ addr+description≤l.frame+90) ∧
        (f.control+29<addr ∨ addr+description≤f.control+29))
    (bodies : ∀ j, o.placed.headerWidth+(boxBody (o.placed.factors j)).length≤description)
    (sizes : ∀ j, (boxBody (o.placed.factors j)).length<2^o.placed.headerWidth)
    (bindings : o.extra=bindingRows reports[j].bundles (reports[j].localStart ((reports.take j.val).foldl (fun z c => c.after z) cursor)))
    (supplement : o.layout.supplement=rl.supplement+reports[j].number*rl.supplementStride)
    (counters : o.layout.counters=rl.counters+2*reports[j].number)
    (reportWords : o.layout.reportWords=(fieldList vector o.placed.reports).length)
    (counterFit : o.layout.counters+1<2^w) (apart : endAddr≤o.layout.merged)
    (suppLo : pubHigh≤o.layout.supplement) (suppHi : o.layout.supplement+(o.extra.flatMap record).length<2^w) :
    MergeFields o table four i next := by
  have after : a.fragments.start ≤ a.before.limit := by
    rw [a.before.footprint]
    have top : a.fragments.start ≤ a.before.start := by
      change a.fragments.start ≤ a.fragments.limit
      rw [a.fragments.footprint]
      omega
    omega
  have fromOutput {addr : ℕ} (below : addr < a.fragments.start) (root : addr ≠ l.frame+90) (control : addr ≠ f.control+29) :
      readings next addr = readings r.val.2.2 addr :=
    signedBuilder_original emitted l next built (after.trans high.1) (after.trans high.2) below root control
  have read (addr : ℕ) (lo : pubLow≤addr) (hi : addr<pubHigh) : readings next addr=readings r.val.2.2 addr :=
    fromOutput (hi.trans_le range.1) (by rcases range.2.1 with h|h <;> omega) (by rcases range.2.2 with h|h <;> omega)
  have last := geo.endAddress
  have ptr := prefixEnd
  have saved := supplement_at_builder allocation seed r j emitted l next built lowFrame lowControl high
  refine MergeFields.ofPublished o next (readings r.val.2.2) geo row controls prefixEnd ?_ ?_ ?_ ?_ ?_
    bodies sizes reports[j] _ saved bindings supplement counters reportWords counterFit apart (geom.2.trans suppLo) suppHi
  · intro d
    exact read _ (desc.1.trans (Nat.le_add_right ..)) (by have := d.isLt; have := desc.2; omega)
  · intro d
    exact read _ (words.1.trans (Nat.le_add_right ..)) (Nat.add_lt_add_left d.isLt _ |>.trans_le words.2)
  · intro d
    exact read _ (geom.1.trans (Nat.le_add_right ..)) (Nat.add_lt_add_left d.isLt _ |>.trans_le geom.2)
  · intro k hk
    have low₀ := desc.1
    have high₀ := desc.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rw [←prefixEnd]
    exact read _ (by omega) (by omega)
  · intro u member b used
    obtain ⟨before,root,control⟩ := slot u member
    have bit := b.isLt
    have eqn := fromOutput (addr := o.placed.slot u+b.val) (by omega) (by rcases root with h|h <;> omega)
      (by rcases control with h|h <;> omega)
    exact eqn.trans (delivered u member b used)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPhysicalSparseReportRead

/-! # Identifying the signed report recovered by the native sparse packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation CellSparse CellSparse.Packet
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0152 (record_append)

/-- Decode an arbitrary actual sparse-report return at its native ordinal.
Both the counters and the raw digits refer to this very returning state. -/
theorem returned_report_binding {w description : ℕ} {l : ReportLayout}
    {cs : List (ReportCell l)} {q : ReportCursor} {pub : Arg → Word w} {m : Memory w}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    (alloc : ReportAllocation pre post banks l cs q) (seed : PreparedReportInput pub m cs q description)
    {mac : TeamOpcode.Macros w 8} {s : Bank w} (r : Returns prepareCellReports pub mac s m) :
    let rows := ((assignedReportReturnEquiv seed mac s).symm r).val
    ∀ i : Fin rows.length, rows[i.val].BindingReadback
      ((rows.take i.val).foldl (fun a c => c.after a) q) (readings r.val.2.2) := by
  intro rows i
  have actual := assignedReportReturn_bindingReadback alloc seed mac s ((assignedReportReturnEquiv seed mac s).symm r) i
  rwa [Equiv.apply_symm_apply] at actual

/-- On a shared returned report RAM, the sparse cell's entire physical
suffix is the sampled count and use string, including unused zero digits. -/
theorem ReportCell.BindingReadback.sparseTail {w : ℕ} {mem : Memory w} {l : ReportLayout}
    {report : ReportCell l} {cursor : ReportCursor}
    (readback : report.BindingReadback cursor (readings mem))
    {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {data : ℕ → ℕ → Bool} {i : ℕ}
    (c : FragmentRows.SparseCell a f mem data i) (global : c.number.val=report.number)
    (tailBase : a.before.tailWidths=l.tailWidths)
    (bank : readings mem (f.host.cells+2*c.number.val+1)=report.external)
    (supply : readings mem (f.supplied+c.number.val)=report.supplied) : c.tail=report.bits := by
  have len := c.tailLength
  rw [tailBase,global,readback.width] at len
  have same : c.tail.length=report.bits.length := len.symm.trans report.bits_length.symm
  apply List.ext_getElem same
  intro j hj hj'
  have observed := readback.bits ⟨j,by simpa using hj'⟩
  have physical := c.reports j hj
  rw [bank,supply] at physical
  rw [List.getElem_map] at observed
  have flags : c.tail[j].toNat=report.bits[j].toNat := physical.symm.trans observed
  cases h : c.tail[j] <;> cases h' : report.bits[j] <;> simp_all

/-- Recover the binding rows from the native supplement source and its two
published counters. The decoder uses only the builder's input memory. -/
def readBindingRows (mem : ℕ → ℕ) (supp ctr : ℕ) : List Record :=
  let fields := List.ofFn (fun j : Fin (mem (ctr+1)) => mem (supp+j.val))
  ((list readRecord (mem ctr :: fields)).map Prod.fst).getD []

/-- Read the actual source record sequence before the task builder splices
it onto a private directory. No prior decoded record sequence is required. -/
theorem ReportCell.SupplementStored.readBindingRows {l : ReportLayout} {c : ReportCell l}
    {q : ReportCursor} {mem : ℕ → ℕ} (stored : c.SupplementStored q mem) :
    readBindingRows mem (l.supplement+c.number*l.supplementStride) (l.counters+2*c.number) =
      bindingRows c.bundles (c.localStart q) := by
  let rs := bindingRows c.bundles (c.localStart q)
  obtain ⟨resident,recordCount,wordCount⟩ := stored
  have fields : List.ofFn (fun j : Fin (mem (l.counters+2*c.number+1)) =>
      mem (l.supplement+c.number*l.supplementStride+j.val)) = rs.flatMap record := by
    apply List.ext_getElem (by simpa only [List.length_ofFn] using wordCount)
    intro j hj hr
    rw [List.getElem_ofFn]
    exact resident ⟨j,hr⟩
  have parsed : list readRecord (rs.length :: rs.flatMap record) = some (rs,[]) := by
    simpa only [fieldList,List.append_nil] using list_append record readRecord record_append rs []
  change DiagonalTallyCellReports.readBindingRows _ _ _=rs
  unfold DiagonalTallyCellReports.readBindingRows
  rw [fields,recordCount]
  change ((list readRecord (rs.length :: rs.flatMap record)).map Prod.fst).getD [] = rs
  rw [parsed]
  rfl

/-- Uniqueness of the variable-length record sequence in the real typed
packet. Actual record and word counts are separate native address fields. -/
private theorem records_eq {xs ys : List Record} (count : xs.length=ys.length)
    (body : xs.flatMap record=ys.flatMap record) : xs=ys := by
  let d (rows : List Record) : Directory := ⟨[],rows,[]⟩
  have equal : words (d xs) 0=words (d ys) 0 := by simp [words,d,fieldList,count,body]
  have decoded := congrArg parse equal
  rw [parse_words,parse_words] at decoded
  exact congrArg (fun p : ℕ × Directory => p.2.records) (Option.some.inj decoded)

/-- The supplement retained through the true argument-building prefix
contains exactly the ordered bindings written by the chosen report. -/
theorem ReportCell.SupplementStored.mergeRows {w table controls i : ℕ} {Slot : Type}
    {o : CellPacket.Supplement.Batch.Owned Slot} {m : Memory w}
    {l : ReportLayout} {c : ReportCell l} {q : ReportCursor}
    (saved : c.SupplementStored q (readings m))
    (merge : Evaluator.ScheduleClock.MergeFields o table controls i m)
    (counter : o.layout.counters=l.counters+2*c.number)
    (source : o.layout.supplement=l.supplement+c.number*l.supplementStride) :
    o.extra=bindingRows c.bundles (c.localStart q) := by
  obtain ⟨bits,rc,wc⟩ := saved
  have count := merge.privateCount
  have len := merge.privateWords
  rw [counter,rc] at count
  rw [counter,wc] at len
  apply records_eq count.symm
  apply List.ext_getElem len.symm
  intro j hj hj'
  have first := merge.original.supp ⟨j,hj⟩
  rw [source] at first
  exact first.symm.trans (bits ⟨j,hj'⟩)

end DiagonalTallyCellReports

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited
open RoutingISA RoutingISA.SparseExterior RoutingISA.CompactMachine Cube.Physical CellSparse
open DiagonalTallyCellReports
open scoped Classical

variable {D R r literalWidth link V g m n entries desc w : ℕ}
variable (arena : SignedTaskArena.Layout) (N : Network D (FreeBlock R V) (fun _ => g))
variable (cell : N.Site → Fin arena.fragments.cells) (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
variable (head base : ℕ) (old returned : Memory w)
local notation "f" => FragmentRows.Layout.fromFrame head (readings returned)
variable (fits : (FragmentRows.Layout.fromFrame head (readings returned)).Fits w (readings returned))
variable (cells : arena.fragments.cells=(FragmentRows.Layout.fromFrame head (readings returned)).cells)
variable (rows : CableRows N cell edgeID portID (FragmentRows.Layout.fromFrame head (readings returned)).host (readings returned))
variable (hg : 0<g) (room : r*(2*literalWidth+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ)
variable (place : LivePlacement N cell edgeID portID lp)
local notation "supplied" => (fun c : ℕ => (readings returned) (FragmentRows.Layout.supplied f+c))
variable (counts : ∀ c, (readings returned) ((FragmentRows.Layout.fromFrame head (readings returned)).supplied+c.val)=suppliedSize N cell c)
variable (privateAfter : ∀ j : Fin entries, (readings returned) ((FragmentRows.Layout.fromFrame head (readings returned)).supplied+(pp j.val).1) ≤ (pp j.val).2)
variable (input : FreePort R r literalWidth → Bool) (ends : Bool → LiveBit N cell → Bool)
local notation "bank" => fillFree hg room input (fun _ => false)
local notation "data" => endData N cell edgeID portID bank ends
local notation "dir" => freeDirectory R r literalWidth link V g entries desc
local notation "published" => readings (Directory.ISA.publish old head base (Packing.Directory.Layout.directory dir pp lp))

include rows place counts privateAfter in
/-- The compact source attached to an actual native cell restores its routed
bank followed by exactly the bits selected by the physical report scan. -/
theorem owned_report_values {ordinal : ℕ} (c : FragmentRows.SparseCell arena f returned data ordinal)
    {l : ReportLayout} (report : ReportCell l) (cursor : ReportCursor)
    (readback : report.BindingReadback cursor (readings returned))
    (global : c.number.val=report.number) (tailBase : arena.before.tailWidths=l.tailWidths)
    (external : (readings returned) ((f).host.cells+2*c.number.val+1)=report.external)
    (width : (readings returned) ((f).supplied+c.number.val)=report.supplied)
    (original : readings old (head+8)=base) (apart : head+9 < base)
    (rowRoom : ((dir).directory pp lp).length < 2^w)
    (words : ∀ i : Fin ((dir).directory pp lp).length, ∀ x ∈ ((dir).directory pp lp)[i.val].words, x<2^w)
    (ptr : (readings returned) (head+8)=published (head+8)) (num : (readings returned) (head+9)=published (head+9))
    (kept : ∀ addr, base ≤ addr → addr < base+7*((dir).directory pp lp).length → (readings returned) addr=published addr) :
    (c.owned (fit:=fits) (cells:=cells)).field.values =
      List.ofFn (Placement.endSupply N cell c.number edgeID portID bank ends) ++ report.bits := by
  have actual := emitted_owned_values (entries:=entries) (desc:=desc) arena N cell edgeID portID head base old (readings returned)
    fits cells rows hg room pp lp place counts privateAfter input ends c.number
    ((readings returned) ((f).host.cells+2*c.number.val+1)) c.tail original apart rowRoom words ptr num kept c.ordered
  exact actual.trans (congrArg (List.append _) (readback.sparseTail c global tailBase external width))

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPinnedArgumentWindowData

/-! # A public schedule and the charge of every sparse source reached on it -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM BorderVNP.Cube Physical ScheduleClock DiagonalTallyCellReports CellDispatch

/-- The owner table is chosen at the end of the true public schedule. A
report may be submitted afterwards on that table; its chronological
argument trace and all private directory probes fit the same allowance. -/
structure PublishedArgumentWindow {teams n w : ℕ} {A : Type} [Fintype A]
    (a : SignedTaskArena.Layout) (id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {u : Fin (teams+1)} (p : (U u).Prefix id)
    (decl : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d) (recv : A → Fin a.cube.cells) (incoming : A → ℕ)
    (X description wp wd copies parameters expBits : ℕ) (fr : FragmentRows.Layout) (ctrl : CellControlRows.Layout)
    (emitted : ℕ → ℕ) (budget : ℕ) where
  /-- Grouping input read from the original public interval return. -/
  profile : ℕ → ℕ
  /-- Word image after the native greedy allocation. -/
  assigned : ℕ → ℕ
  /-- The owner table was written by the selected greedy program. -/
  scheduled : GroupWeights.ScheduleResult (LocalRow.weightLayout a.cube ((U u).pub 0).val decl.1.val)
    (LocalRow.teamLayout a.cube teams) profile assigned
  /-- Underlying network labels and delivered widths for those very weights. -/
  image : GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube ((U u).pub 0).val decl.1.val)
    profile a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv incoming
  /-- The actual local and joint group guards on the elected word image. -/
  pass : (TeamBudget.Layout.mk (teams+1) X a.cube.teamTotals).Passes assigned
  /-- A source on the elected table determines a bound for the original
  native prefix, including probes in the issued private directory. -/
  charge : let pub := (U u).pub
    let V := visits id U p
    let input := afterRoute id U p
    ∀ (Site E I P : Type) [Fintype P] (native : SparseSource id U p)
      (S : SparseReportSources Site E I P a.cube decl label recv incoming assigned u.val description wp wd copies
        parameters expBits native.source fr (readings V.reports.val.2.2) ctrl emitted),
      ProducedRoster a ctrl emitted S.places S.geometry S.extra native.source →
      ∀ cursor : ReportCursor, PreparedReportInput pub V.controls.val.2.2 S.reportRows cursor description →
      traceCost input.val.1+privateDirectoryTicks pub input.val.2.2 ≤ budget

/-- Identify the native fragment and emitter memory once, before choosing
the existential report source. This preserves both chosen schedule images. -/
theorem PublishedArgumentWindow.of_emitted {teams n w : ℕ} {A : Type} [Fintype A] (a : SignedTaskArena.Layout)
    (id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) (u : Fin (teams+1)) (p : (U u).Prefix id)
    (decl : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d) (recv : A → Fin a.cube.cells) (incoming : A → ℕ)
    (X description wp wd copies parameters expBits : ℕ) (ctrl : CellControlRows.Layout)
    (emitted current : ℕ → ℕ) (budget : ℕ) (same : emitted=current)
    (fr : FragmentDirectoryInput (U u).pub (visits id U p).reports.val.2.2)
    (profile assigned : ℕ → ℕ)
    (schedule : GroupWeights.ScheduleResult (LocalRow.weightLayout a.cube ((U u).pub 0).val decl.1.val)
      (LocalRow.teamLayout a.cube teams) profile assigned)
    (image : GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube ((U u).pub 0).val decl.1.val)
      profile a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv incoming)
    (pass : (TeamBudget.Layout.mk (teams+1) X a.cube.teamTotals).Passes assigned)
    (charge : ∀ (Site E I P : Type) [Fintype P] (native : SparseSource id U p)
        (S : SparseReportSources Site E I P a.cube decl label recv incoming assigned u.val description wp wd copies
          parameters expBits native.source fr.layout (readings (visits id U p).reports.val.2.2) ctrl current),
        ProducedRoster a ctrl current S.places S.geometry S.extra native.source →
        ∀ cursor : ReportCursor, PreparedReportInput (U u).pub (visits id U p).controls.val.2.2 S.reportRows cursor description →
        traceCost (afterRoute id U p).val.1+privateDirectoryTicks (U u).pub (afterRoute id U p).val.2.2 ≤ budget) :
    ∃ window : PublishedArgumentWindow a id U (u:=u) p decl label recv incoming X description wp wd copies parameters expBits
      (FragmentRows.Layout.fromFrame ((U u).pub 0).val (readings (visits id U p).reports.val.2.2)) ctrl emitted budget,
      window.profile=profile ∧ window.assigned=assigned := by
  have found : ∃ window : PublishedArgumentWindow a id U (u:=u) p decl label recv incoming X description wp wd copies parameters
      expBits fr.layout ctrl current budget, window.profile=profile ∧ window.assigned=assigned :=
    ⟨⟨profile,assigned,schedule,image,pass,charge⟩,rfl,rfl⟩
  rw [fr.loaded,←same] at found
  exact found

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorReturnedControlEntry

/-! # All four control stages on one recovered evaluator memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator
open BorderVNP.Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open NativeIntervals HostAddress VPVNP.MotifBase

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

variable {dim sites ports cellBits lenBits geometryBits J A geoOrigin m : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (N : Network dim P bits) (cell : N.Site → Fin ar.cells) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin ar.cables) (portID : P ↪ Fin ports)
variable (geoFields : Fields sites ar.cables ports ar.cells cellBits lenBits geometryBits σ) {x : σ → Bool}
variable {old : Fin J → Fin sites} {live : Fin A → Fin ports}
variable (il : NativeIntervals.Layout) (previous dir : ℕ → ℕ) {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin m ↪o Fin il.count} {label : Fin ar.cells → Label (ar.n+1) ar.header.d} {hz : ar.header.d^(ar.n+1)=il.alphabet}
variable (rows : PhysicalRows N cell il previous ord row Fin.valEmbedding label (productCode ar.n ar.header.d il.alphabet hz))
variable (interval : il.Image previous il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ ar.header.blocks*(ar.h*ar.b))

include rows interval cap in
/-- The actual returned owned memory is the input of the native four-program
control suffix. Its padding and copy operands come from the same authentic
history. The signed control and stable-sort words refer to the directory
producer's memory, before the data, shared and private packet writers. -/
theorem SharedWriters.returned_control_entry (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {controls broadcast width : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output=ar.records)
    (source : src u=readings W.sharedInput)
    (fit : il.Fits w previous) (fields : il.Fields previous) (atFrame : il.frame=readings (H u).pub 0)
    (space : HostScatter.CableColumns ar il.frame il previous) (widths : il.widths=ar.widthBase)
    (low : ∀ z<ar.publicBase, dir z=readings initial z)
    (entry : NativeEntry ar il.frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast dir) (readings initial) (readings W.dataInput))
    (fixed : CubeAllocation.HostPointers ar il.frame (readings initial))
    (rep : Represents N cell aux siteID edgeID portID geoFields x) (codes : ∀ c, (geoFields.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^geometryBits)
    (supplyRoom : ∀ c, suppliedSize N cell c ≤ ar.cellStride) {geometry : ℕ → ℕ}
    (header : Header il.frame geoOrigin ar.cables ar.cells J (readings initial)) (image : Image geoFields old live x geoOrigin geometry)
    (previousGeo : ∀ z, geoOrigin ≤ z → z<geoOrigin+5*ar.cables → readings initial z=geometry z)
    (start : il.frame+112 ≤ geoOrigin) (before : geoOrigin+5*ar.cables ≤ ar.header.header)
    (task : SignedTaskArena.Layout) (arena : task.cube=ar)
    {offsets control liveBase portsCount bundles bankBits : ℕ}
    (bundleOwner : Fin bundles → Fin task.cube.cells) (bundleHeader : Fin bundles → Packing.BottomReports.BundleHeader)
    (openFields : task.OpenFields u.val il.frame offsets control liveBase portsCount bundles (readings W.dataInput))
    (controlWords : ∀ j : Fin 37, readings W.dataInput (control+j.val)=task.controls j.val)
    (openRoom : task.OpenRoom il.frame offsets control liveBase portsCount bundles (2^bankBits) w)
    (bank : task.p.bundleInverse=task.p.bundlePayload+2^bankBits)
    (sort : Packing.BottomReports.BundleSort.SectionSpec openRoom.markers bundleOwner bundleHeader (readings W.dataInput) task.p.bundlePayload)
    (first : il.frame+112 ≤ control) (payload : control ≤ task.p.bundlePayload) :
    let program := task.openInputs u.val il.frame offsets control liveBase portsCount bundles bankBits bundleOwner bundleHeader
    let frame := readings (F.pub u) 0
    let mem := readings (F.output u)
    Padding.Returned ar decl.1 group u frame w mem (fun k => dir (il.widths+k)) ∧
      OpenSuffix.Ready program frame mem w ∧ OpenSuffix.Placement program ar task.before frame mem := by
  subst ar
  intro program frame mem
  have base : frame=il.frame := (congrFun (congrArg readings (handoff.pub u)) 0).trans atFrame.symm
  have room := handoff.room u
  have chunk : 0 < task.cube.h*task.cube.b := by
    by_contra! zero
    have positive := room.payload
    simp [Nat.eq_zero_of_le_zero zero] at positive
  obtain ⟨keep,host⟩ := writer.returned_host_ready N cell aux siteID edgeID portID geoFields il previous dir rows interval cap
    symbols handoff receipt u W ready records source fit fields atFrame space widths low entry fixed rep codes fieldRoom supplyRoom
    header image previousGeo start before room.alphabet chunk room.stopFit
  have pad := writer.returned_padding N cell il previous dir rows interval cap symbols handoff receipt u W ready records
    source fit fields atFrame space widths low entry fixed
  have written := keep.from_written entry.low
  change Padding.Returned task.cube decl.1 group u frame w mem _ at pad
  change CubeAllocation.HostRetention task.cube frame (readings W.dataInput) (readings W.dataInput) mem at written
  change CubeAllocation.HostReady task.cube frame mem w at host
  rw [base] at pad written host ⊢
  exact ⟨pad,task.owned_open_ready bundleOwner bundleHeader written host openFields controlWords openRoom bank sort first payload pad.header pad.fits⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end
