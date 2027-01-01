module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0460
public import OAI.Computability.BorderVNP.PlaneProof.S0228
public import OAI.Computability.BorderVNP.PlaneProof.S0459B
public import OAI.Computability.BorderVNP.PlaneProof.S0455B
public import OAI.Computability.BorderVNP.PlaneProof.S0430
public import OAI.Computability.BorderVNP.PlaneProof.S0433B
public import OAI.Computability.BorderVNP.PlaneProof.S0462
public import OAI.Computability.BorderVNP.PlaneProof.S0420B
public import OAI.Computability.BorderVNP.PlaneProof.S0424

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPrepPublic

/-! # Recovering the public profile from every native signed preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally GeometryFrameEncoding

variable {w dim K h : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}

private theorem groups_deterministic (n bits : ℕ) : (scheduleGroups n bits).deterministic=true := by
  simp only [scheduleGroups,Code.block,Code.deterministic,CubeHeaderInstall.install_deterministic,
    show LabelIndex.directoryProgram.deterministic=true by decide,show NativeIntervals.prepare.deterministic=true by decide,
    show CubePowers.install.deterministic=true by decide,show HeaderDecode.program.deterministic=true by decide,
    show CubeLengths.minimum.deterministic=true by decide,show GroupWeights.checkedSchedule.deterministic=true by decide,
    show CellBanks.install.deterministic=true by decide,show PairDirectory.directory.deterministic=true by decide,
    show Transmission.DataWriter.program.deterministic=true by decide,show SharedRows.program.deterministic=true by decide,
    Bool.and_self]

/-- The concrete geometry evaluator runs before any routing operation. The rest
of the public schedule introduces no choices, including all its validation branches. -/
theorem schedule_geometry (p : Returns (schedule dim K h) pub mac s m) :
    ∃ e : Returns GeometryAdvice.reconstruct pub mac s m,
      p.val.1.flatMap TeamRAM.Event.choices=e.val.1.flatMap TeamRAM.Event.choices := by
  have first : Runs pub mac (.seq (.seq GeometryAdvice.reconstruct PrivatePlacement.program)
    (.seq Packing.Directory.ISA.program (scheduleGroups dim (selectorWidth dim K h)))) s m
    p.val.1 p.val.2.1 p.val.2.2 := p.property
  obtain ⟨_,_,es,fs,eq,epoch,rest⟩ := Runs.seq_iff.mp first
  obtain ⟨_,_,a,d,ea,geom,place⟩ := Runs.seq_iff.mp epoch
  have no := Pins.noChoices rest (by
    simp only [Code.deterministic,show Packing.Directory.ISA.program.deterministic=true by decide,
      groups_deterministic,Bool.and_self])
  exact ⟨⟨(_,_,_),geom⟩,by simp only [eq,ea,List.flatMap_append,no,Pins.noChoices place (by decide),List.append_nil]⟩

variable {u o b : ℕ} (f : BroadcastFrame) (a : GeometryAdvice.Stripe) (L : Pins.Layout)
    (P : Pins.ProcessorFields L) (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val)
    (layout : GeometryOutput.Placement pub l base start a.dense src t)
    (physical : GeometryAdvice.PhysicalInput pub m f a L P l base start src t x)

include fit space layout physical in
/-- A returned native public schedule forces its *actual* selected profile to be valid
and consumes zero private bits. The interpreter's free-input instruction is dormant
because the actual physical table has `Fin 0` free inputs. -/
theorem schedule_profile (p : Returns (schedule dim K h) pub mac s m) :
    GeometryOutput.validBit t (Sum.elim x Fin.elim0)=true ∧ p.val.1.flatMap TeamRAM.Event.choices=[] := by
  obtain ⟨g,ge⟩ := schedule_geometry p
  have valid : GeometryOutput.validBit t (Sum.elim x Fin.elim0)=true := by
    cases v : GeometryOutput.validBit t (Sum.elim x Fin.elim0) with
    | false => exact (GeometryAdvice.reconstruct_invalid pub mac s m f a L P l base start src t x
        fit space layout physical v g.property).elim
    | true => rfl
  obtain ⟨es,z,mz,r,_cost,bits,_image⟩ := GeometryAdvice.reconstruct_runs pub mac s m f a L P l base start src t x
    fit space layout physical valid
  let e : Returns GeometryAdvice.reconstruct pub mac s m := ⟨(es,z,mz),r⟩
  have eq := return_eq_of_empty pub mac (by decide) e g bits
  exact ⟨valid,ge.trans ((congrArg (fun p : Returns GeometryAdvice.reconstruct pub mac s m =>
    p.val.1.flatMap TeamRAM.Event.choices) eq).symm.trans bits)⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPrepReportDirectory

/-! # Seeding the native report tape from the two physical owner directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open RoutingISA DiagonalTallyAllocation VPVNP.BurstRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0446B (published_read data_banks)

variable {w description : ℕ} {pub : Arg → Word w} {m : Memory w}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {l : ReportLayout} {q : ReportCursor}
    (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout)
    (owner : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)
    (raw : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)

private theorem publishedSeed (bind : Bindings pre d rows l) (seed : l.seed q (raw (l.frame+90)) raw)
    (controlBefore : l.control+28 ≤ banks.bankStart) (controlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (frameBefore : l.frame+96 ≤ banks.bankStart) (bankBefore : banks.bankStart ≤ pre.start) :
    let middle := grouped d owner source raw
    let cs := directoryCells d rows l owner source middle counts
    l.seed q cs.length (rows.published middle) := by
  intro middle cs
  have cuts := data_banks d rows l bind
  have keep (a : ℕ) (ha : a<pre.start) (ne : a≠l.frame+90) : rows.published middle a=raw a := by
    rw [published_read _ _ _ (by simp only [CellControlRows.Layout.outputs,bind.frame]; omega)]
    exact d.image_outside _ raw d.cells a (.inl (by omega)) (.inl (by omega))
  have fr (j : ℕ) (hj : j<96) (hn : j≠90) := keep (l.frame+j) (by omega) (by omega)
  have ct (j : ℕ) (hj : j<28) := keep (l.control+j) (by omega) (by omega)
  obtain ⟨p92,_,p95,p81,p44,c17,c19,c22,c23,c24,c25,c26,c27⟩ := seed
  refine ⟨(fr 92 (by decide) (by decide)).trans p92,?_,(fr 95 (by decide) (by decide)).trans p95,
    (fr 81 (by decide) (by decide)).trans p81,(fr 44 (by decide) (by decide)).trans p44,
    (ct 17 (by decide)).trans c17,(ct 19 (by decide)).trans c19,(ct 22 (by decide)).trans c22,
    (ct 23 (by decide)).trans c23,(ct 24 (by decide)).trans c24,(ct 25 (by decide)).trans c25,
    (ct 26 (by decide)).trans c26,(ct 27 (by decide)).trans c27⟩
  simp [CellControlRows.Layout.published,bind.frame,cs,directoryCells]

/-- The original frame pointers and private site receipts give the native tape
bijection at the end of stable bundle grouping and compact owned-row publication.
Slot 90 is obtained from the actual number of owned cells at this return. -/
theorem preparedInput_owned (bind : Bindings pre d rows l) (fp : (pub 0).val=l.frame)
    (seed : l.seed q (raw (l.frame+90)) raw) (rowRoom : rows.Room w) (ctl : l.ScannerControls raw)
    (controlBefore : l.control+28 ≤ banks.bankStart) (controlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (receipt : ∀ j, (∃ c∈directoryCells d rows l owner source (grouped d owner source raw) counts, (owner j).val=c.number) →
      (source j).delivered l description raw ∧ (source j).SiteRoom l w description)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets<2^w)
    (rawRoom : l.fieldWidth+l.bodyCap<2^w) (space : post.fresh<2^w) :
    let middle := grouped d owner source raw
    let cs := directoryCells d rows l owner source middle counts
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
      (∀ c∈cs, c.privateWires+c.supplied+c.tailWidth<2^w) →
      readings m=rows.published middle → PreparedReportInput pub m cs q description := by
  intro middle cs alloc slots privateEnd image
  have data := physicalInput_owned d rows l owner source bind w description raw counts rowRoom ctl controlBefore
    controlFrame receipt alloc slots
  have ready := publishedSeed d rows owner source raw counts bind seed controlBefore controlFrame alloc.frameBefore
    (Nat.le_trans (Nat.le_add_right ..) alloc.bankBefore)
  exact alloc.preparedInput fp (image ▸ ready) (image ▸ data) slots controlBefore privateEnd width coords rawRoom space

/-- The seed also applies to a memory carrying the full site catalog. -/
theorem preparedInput (bind : Bindings pre d rows l) (fp : (pub 0).val=l.frame)
    (seed : l.seed q (raw (l.frame+90)) raw) (rowRoom : rows.Room w) (ctl : l.ScannerControls raw)
    (controlBefore : l.control+28 ≤ banks.bankStart) (controlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (receipt : ∀ j, (source j).delivered l description raw ∧ (source j).SiteRoom l w description)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets<2^w)
    (rawRoom : l.fieldWidth+l.bodyCap<2^w) (space : post.fresh<2^w) :
    let middle := grouped d owner source raw
    let cs := directoryCells d rows l owner source middle counts
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
      (∀ c∈cs, c.privateWires+c.supplied+c.tailWidth<2^w) →
      readings m=rows.published middle → PreparedReportInput pub m cs q description :=
  preparedInput_owned d rows owner source raw counts bind fp seed rowRoom ctl controlBefore controlFrame
    (fun j _ => receipt j) width coords rawRoom space

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNativePreRead

/-! # The complete prepared history on the machine's original grouped port numbering

The outer port capacity is recursively flattened in the named run and written
as a power in the frozen schema. The resulting equality of capacities changes
the type of the public header while preserving its numerical coordinates and
the genuine private site programs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.PhysicalEpochs Inherited WorkWords FrozenTape EnrichedOuter ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : FrozenTape.Format) (t : ℕ) (ht : t<T)

variable (p : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start))
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (fit : (before S start t 0).sites ≤ 2^w)
    (c : Fin (fan S) → Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)

local notation3 "comp" => C.atLevel t ht
local notation3 "Fmt" => ProgramSchemas.epoch S start w base t
local notation3 "nextFmt" => ProgramSchemas.stage S start w base t 0

private theorem installed_port_cast {n n' : ℕ} (port : Port (fan S) P t ↪ Fin n) (hn : n=n') (i : Fin (fan S)) :
    (comp).epoch.installedPrivatePrograms ((comp).program.privateSiteRows (port.trans (finCongr hn).toEmbedding) (seeds t)) c old i =
      (comp).epoch.installedPrivatePrograms ((comp).program.privateSiteRows port (seeds t)) c old i := by
  subst n'
  have same : (port.trans (finCongr (rfl : n=n)).toEmbedding) = port := DFunLike.ext _ _ fun _ => rfl
  rw [same]

/-- The complete prepared tape, on exactly the `Compiled.privateSiteRows` consumed by the
native history replay. All address guards follow from the actual child capacity and word fit. -/
theorem tapePre_native_image (i : Fin (fan S))
    (read : ∀ j, Boundary.WidthReads (c j).val (old j) (fun z => x (j,.inl z)))
    (previous : (Fmt).schema.Image (fun z => x (i,.inr z)) ((c i).val.rows.site.trans Fin.valEmbedding)
      (fun v => (old i v).program))
    (portOK : (p.outer S start t).Reads (c i).val.pack.layout (c i).val.rows.site (privatePorts S leaf t))
    (portWidth : (PortTable.mk _ leaf p).Widths bits w)
    {B : ℕ} (childCap : ∀ j, SiteCap (c j).val.route (Subdivision.publicProgramData (old j)) true B)
    (leafFit : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*B < 2^w) (one : 1 < 2^w) :
    (nextFmt).schema.Image (fun z => (tapePre C base t ht (prepHeader (S := S) t p) fit).eval x (i,.inr z))
      ((((comp).epoch.run c).flat i).val.names.sites.trans Fin.valEmbedding)
      (fun v => ((comp).epoch.installedPrivatePrograms (C.privateSiteRows leaf seeds t ht) c old i v).program) := by
  let eqn := input_port_count (S := S) (start := start) t
  let port := privatePorts S leaf t
  let header := prepHeader (S := S) t p
  have portRead := castHeader_reads (c i).val.pack.layout (c i).val.rows.site port eqn (p.outer S start t) portOK
  have width := p.outer_widths leaf S start portWidth t
  have headFit (j) : header.width j < 2^w := width.fit (Fin.cast eqn.symm j)
  have cells := (comp).prep_room (C.privateSiteRows leaf seeds t ht) c old childCap leafFit i
  have both (v b) : value (fun j => x (i,.inl (.inr ((c i).val.rows.site v,b,j)))) =
      if b then (old i v).program.size else (old i v).program.work := by
    simpa only [assignedColumn,Frame.initial_eval] using ((read i).covers b).live v
  have image := tapePre_image C base t ht header fit c old x (port.trans (finCongr eqn).toEmbedding) (seeds t)
    i (fun j => (read j).geometry) both previous portRead headFit one cells.1 cells.2.1 cells.2.2
  rw [installed_port_cast C t ht seeds c old port eqn i] at image
  exact image

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalSelectedWidth

/-! # Auxiliary address widths of every selected native history

The exporter obtains work and full extents from one fixed width-augmented
selected schedule. Both are those of the recursively installed terminal
site programs of the history encoded in the input broadcast.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.PhysicalEpochs EnrichedOuter TerminalCells
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (C : Compiled bits deep budget cap w)
    (p : WorkWords.Ports np) (ranges : WidthRanges S start T w) {X : Type} [Fintype X] {reserve : ℕ}
    (widthBase : Frame X (Boundary.OuterWidthPins S start (boundaryShape S start) w 0))
    (widths : ℕ → ℕ) (ord : ∀ j, Machine.Guess S start (fun _ _ => w) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation "widthHist" => compile (WidthFrames.steps (widthFrames C p ranges)) T le_rfl (repeatLeaf (fan S) widthBase T)
local notation "sh" => boundaryShape S start T
local notation "geo" => Boundary.Pins S start (boundaryShape S start) w T

/-- The history-independent projection used as the route exporter's actual
auxiliary width source. -/
noncomputable def nativeWidthColumn (extent : Bool) :
    Frame ((X ⊕ Fin reserve) ⊕ geo) (Fin (sh).sites × Fin w) :=
  broadcastColumn widthHist (broadcastOrder (fan S) widths ord T) fit extent

/-- Connecting the augmented history to the native word costs only its
own gates, with no gate charge per copied input or output. -/
theorem nativeWidthColumn_size (extent : Bool) :
    (C.nativeWidthColumn p ranges widthBase widths ord fit extent).size = (widthHist).size := by
  exact broadcastColumn_size ..

variable (port : P ↪ Fin np)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ) (B : ℕ) (x : X → Bool)
    (leaf : Admissible (Boundary.Good (S:=S) (start:=start) (bits:=bits) (shape:=boundaryShape S start) (w:=w) budget) 0)
    (old : Site.Programs leaf.val.pack.layout)
    (base : Frame X (Boundary.Pins S start (boundaryShape S start) w 0)) (initial : base.eval x = leaf.val.words)

set_option maxHeartbeats 1500000 in
/-- For the same broadcast and any terminal route-word view, the actual fixed
auxiliary frame names exactly the work or total size of each surviving site
program. It emits zero in every unoccupied slot of the scheduled rectangle. -/
theorem terminal_native_widths (small : (PortTable.mk np port p).Widths bits w)
    (room : 2*(S.publicProgramFactor^T*B)<2^w) (basePorts : p.Reads leaf.val.pack.layout leaf.val.rows.site port)
    (baseCap : SiteCap leaf.val.route old.bankFields true B) (baseRead : Boundary.WidthReads leaf.val old (widthBase.eval x))
    (q : (packHistory leaf C.machine.epoch T).Index) (extent : Bool) (route : geo → Bool) :
    let word := (C.machine.nativeCode leaf base x initial widths ord fit q).val
    WorkWords.Covers ((packHistory leaf C.machine.epoch T).term q).val.rows.flatten.site
      (fun v => let prog := (C.machine.terminalPrivatePrograms (C.privateSiteRows port seeds) number leaf old q v).program
                if extent then prog.size else prog.work)
      (C.nativeWidthColumn p ranges widthBase widths ord fit extent) (Sum.elim (Sum.elim x word) route) := by
  intro word
  apply broadcastColumn_covers widthHist (broadcastOrder (fan S) widths ord T) fit _ _ extent x word route
    (C.machine.nativeCode_readProfile leaf base x initial widths ord fit q)
  exact (C.terminal_widths p port ranges seeds number B widthBase x leaf old small room basePorts baseCap baseRead q).2 extent

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end
