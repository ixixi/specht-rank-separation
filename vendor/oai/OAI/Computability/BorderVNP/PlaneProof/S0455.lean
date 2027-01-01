module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0448B
public import OAI.Computability.BorderVNP.PlaneProof.S0423
public import OAI.Computability.BorderVNP.PlaneProof.S0325
public import OAI.Computability.BorderVNP.PlaneProof.S0446B
public import OAI.Computability.BorderVNP.PlaneProof.S0429
public import OAI.Computability.BorderVNP.PlaneProof.S0423B
public import OAI.Computability.BorderVNP.PlaneProof.S0448
public import OAI.Computability.BorderVNP.PlaneProof.S0389
public import OAI.Computability.BorderVNP.PlaneProof.S0420B
public import OAI.Computability.BorderVNP.PlaneProof.S0415B
public import OAI.Computability.BorderVNP.PlaneProof.S0091

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeReportFiber

/-! # The genuine all-team report preparation fiber for fixed passing cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA VPVNP.BurstRAM DiagonalResidueRAM CellSparse
open scoped Classical

/-- The actual returning report prefix and the residual native cell choices.
The full native memory and registers are included in the uniqueness claim. -/
structure PreparedReturn (w : ℕ) where
  /-- Chronological events of the native report-preparation run. -/
  events : List (TeamRAM.Event w)
  /-- Register bank when report preparation returns. -/
  registers : Bank w
  /-- Memory when report preparation returns. -/
  memory : Memory w
  /-- Residual choice tape and sign bit of each private cell call, in report order. -/
  cells : List (List Bool × Bool)

/-- Inputs and source arena bounds at the report-guessing instruction. -/
structure ReportSetup {l : ReportLayout} {w : ℕ} (pub : Arg → Word w) (m : Memory w) (q : ReportCursor)
    (description : ℕ) (ss : List (AssignedCell l)) : Prop where
  framePointer : (pub 0).val=l.frame
  priorZero : q.prior=0
  seeded : l.seed q ss.length (readings m)
  frameRoom : l.frame+95<2^w
  controlRoom : l.control+27<2^w
  headersRoom : l.headers+6*ss.length<2^w
  rawRoom : l.fieldWidth+l.bodyCap<2^w
  arena : ∀ a : ℕ → Bool, cellInputs w description (tapeCells a 0 (ss.map AssignedCell.report)) q l.headers (readings m)

/-- Successful native report producer and successful fixed-payload cell
returns, using the original event choice stream at the actual site cursor. -/
def PreparedReturn.Passing {l : ReportLayout} {w : ℕ} (p : PreparedReturn w)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (order : ℕ) (ss : List (AssignedCell l)) : Prop :=
  Runs pub mac prepareCellReports s m p.events p.registers p.memory ∧
    BatchReturns w order ss (tapeCells (lookup (p.events.flatMap TeamRAM.Event.choices)) 0
      (ss.map AssignedCell.report)) p.cells

private theorem slice_read (xs : List Bool) {n : ℕ} (hn : xs.length=n) : reportSlice (lookup xs) 0 n=xs := by
  subst n
  apply List.ext_getElem
  · simp [reportSlice]
  · intro i hi hi'
    simp [reportSlice,lookup,List.head?_drop]

/-- A fixed passing set of private/core assignments has one report preparation
history, one resulting memory, and one positive native auxiliary tape at each
cell. Every native return is covered by the actual decoder before applying
the private acceptance conditions. -/
theorem prepare_checked_image {l : ReportLayout} {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (q : ReportCursor) (description order : ℕ) (ss : List (AssignedCell l))
    (setup : ReportSetup pub m q description ss) (ok : ∀ v ∈ ss, v.Passing w order) :
    ∃ p : PreparedReturn w, p.Passing pub mac s m order ss ∧
      TraceOK p.events (ss.flatMap AssignedCell.spelling) p.events.length ∧
      (∀ ret ∈ p.cells, ret.2=false) ∧
      (let rows := tapeCells (lookup (ss.flatMap AssignedCell.spelling)) 0 (ss.map AssignedCell.report)
       traceCost p.events ≤ prepareSetup.slots+cellTicks rows q+(writeFrame 32 60 61 35).slots ∧
       readings p.memory = Function.update (cellImages rows q (readings m)) (l.frame+35) (cellOperands rows q).length) ∧
      (∀ p' : PreparedReturn w, p'.Passing pub mac s m order ss → p'=p) := by
  let cs := ss.map AssignedCell.report
  let expected := ss.flatMap AssignedCell.spelling
  let a := lookup expected
  let rows := tapeCells a 0 cs
  have n := batch_spelling_length w order ss ok
  have eb : reportBits rows=expected := (tapeCells_bits a 0 cs).trans (slice_read expected n)
  obtain ⟨aux,haux⟩ := batch_native w order ss ok
  let choices := aux.map fun u => (u,false)
  obtain ⟨ev,t,mt,run,trace,cost,img⟩ := prepareCellReports_runs pub mac s m l rows q description setup.framePointer setup.priorZero
    (by simpa only [rows,cs,tapeCells_length,List.length_map] using setup.seeded) setup.frameRoom setup.controlRoom
    (by simpa only [rows,cs,tapeCells_length,List.length_map] using setup.headersRoom) setup.rawRoom (setup.arena a)
  have stream := trace.2.1.trans eb
  let p : PreparedReturn w := ⟨ev,t,mt,choices⟩
  have checkedTrace := trace
  rw [eb] at checkedTrace
  refine ⟨p,⟨run,?_⟩,checkedTrace,?_,⟨cost,img⟩,?_⟩
  · change BatchReturns w order ss (tapeCells (lookup (ev.flatMap TeamRAM.Event.choices)) 0 cs) choices
    rw [stream]
    exact (haux a 0 choices).mpr ⟨eb,rfl⟩
  · intro ret hr
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
    rfl
  · rintro ⟨ev',t',mt',choices'⟩ ⟨run',pass'⟩
    obtain ⟨b,covered,_,_⟩ := prepareCellReports_cover pub mac s m l cs q description setup.framePointer setup.priorZero
      (by simpa only [cs,List.length_map] using setup.seeded) setup.frameRoom setup.controlRoom
      (by simpa only [cs,List.length_map] using setup.headersRoom) setup.rawRoom setup.arena run'
    let bs := ev'.flatMap TeamRAM.Event.choices
    have bl : bs.length=(reportBits cs).length := by
      have e := covered.2.1.trans (tapeCells_bits b 0 cs)
      simp only [bs,e,reportSlice,List.length_ofFn]
    have actual := (haux (lookup bs) 0 choices').mp pass'
    have be : bs=expected := (slice_read bs bl).symm.trans
      ((tapeCells_bits (lookup bs) 0 cs).symm.trans actual.1)
    obtain ⟨rfl,rfl,rfl⟩ := prepareCellReports_unique run' run (be.trans stream.symm)
    have er : choices'=choices := actual.2
    subst choices'
    rfl

/-- The true producer and every private call determine a unique path over this
fixed passing team assignment. -/
theorem prepare_checked_unique {l : ReportLayout} {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (q : ReportCursor) (description order : ℕ) (ss : List (AssignedCell l))
    (setup : ReportSetup pub m q description ss) (ok : ∀ v ∈ ss, v.Passing w order) :
    ∃ p : PreparedReturn w, p.Passing pub mac s m order ss ∧
      TraceOK p.events (ss.flatMap AssignedCell.spelling) p.events.length ∧
      (∀ ret ∈ p.cells, ret.2=false) ∧
      (∀ p' : PreparedReturn w, p'.Passing pub mac s m order ss → p'=p) := by
  obtain ⟨p,run,trace,sign,_,unique⟩ := prepare_checked_image pub mac s m q description order ss setup ok
  exact ⟨p,run,trace,sign,unique⟩

/-- The whole team product, at a fixed physical routing/payload assignment.
There is exactly one family of returning native report histories and private
residual tapes, with the canonical bits and positive event signs at each team. -/
theorem all_team_checked_reports {Team : Type*} {w : ℕ} (l : Team → ReportLayout)
    (pub : Team → Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (regs : Team → Bank w) (memory : Team → Memory w) (q : Team → ReportCursor)
    (description : Team → ℕ) (order : ℕ) (ss : ∀ t, List (AssignedCell (l t)))
    (setup : ∀ t, ReportSetup (pub t) (memory t) (q t) (description t) (ss t))
    (ok : ∀ t v, v ∈ ss t → v.Passing w order) :
    ∃! paths : Team → PreparedReturn w, ∀ t, (paths t).Passing (pub t) mac (regs t) (memory t) order (ss t) := by
  choose p hp using fun t => prepare_checked_unique (pub t) mac (regs t) (memory t) (q t) (description t) order
    (ss t) (setup t) (ok t)
  exact ⟨p,fun t => (hp t).1,fun paths passing => funext fun t => (hp t).2.2.2 _ (passing t)⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory

/-! # Original report cells from the mathematical owner and width arrays -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open Packing.BundleDirectory RoutingISA TypedTaskBuilder

variable {J C : ℕ} (l : ReportLayout) (home : Fin J → Fin C) (payload : Fin J → ReportBundle)

/-- A cell's unfilled report holds its original sidecars, at the same offset
as in the native stable bundle grouping. -/
def sourceCell (bank supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (c : ℕ) : ReportCell l :=
  ⟨c,bank c,supply c,privateWidth c,«prefix» (groups home fun j => (payload j).header) c,
    (sourceRows home c).map payload,digits c⟩

/-- The source's per-team row list is determined even before a native
execution has been selected. It contains the actual owned cells in increasing
global order and uses the source bundle ordinal to break ties. -/
def sourceCells (team : ℕ) (who bank supply privateWidth : ℕ → ℕ)
    (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool) : List (ReportCell l) :=
  ((List.range C).filter fun c => decide (who c=team)).map (sourceCell l home payload bank supply privateWidth digits)

variable (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout)
    (host : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)

/-- Reading the four physical columns suffices to identify every file of
actual native candidates with this independently indexed mathematical source. -/
theorem directoryCells_sourceCells (m : ℕ → ℕ) (size : rows.cells=d.cells)
    (who bank supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (read : ∀ c<d.cells, rows.owner m c=who c ∧ m (rows.banks+2*c+1)=bank c ∧
      m (rows.offsets+2*rows.cables+c)=supply c ∧ m (rows.live+2*rows.ports+c)=privateWidth c) :
    directoryCells d rows l host source m digits=sourceCells l host source rows.team who bank supply privateWidth digits := by
  let ids := List.ofFn fun i : Fin (rows.before m rows.cells) => globalCell rows.toLayout m i.val
  have enumerated : ids=(List.range d.cells).filter (fun c => decide (who c=rows.team)) := by
    refine (globalCell_prefix rows.toLayout m _ le_rfl).trans ?_
    rw [size]
    apply List.filter_congr
    intro c hc
    rw [(read c (List.mem_range.mp hc)).1]
  change (List.ofFn _) = _
  rw [show (List.ofFn fun i : Fin (rows.before m rows.cells) =>
        directoryCell d rows l host source m digits (globalCell rows.toLayout m i.val)) =
      ids.map (directoryCell d rows l host source m digits) by simp [ids, List.map_ofFn,Function.comp_def]]
  rw [enumerated]
  apply List.map_congr_left
  intro c hc
  obtain ⟨_,b,s,p⟩ := read c (List.mem_range.mp (List.mem_filter.mp hc).1)
  simp only [directoryCell,sourceCell,b,s,p]

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedSewnMarkedWords

/-! # Marked numeric operands in the signed private program arriving at each cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical

variable {D ae ap be bp : ℕ} {A P U Free Cable : Type}
    [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (progs : Site.Programs N)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "read₀" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port

/-- Old numeric operands keep their values. Each added interval refers to
an address bounded by the new physical site's extent. -/
theorem sewnPrograms_marked (v : N.Site) (bound : ℕ) (old : (progs v).program.ScalarBound bound) :
    let pr := sewnPrograms N lane B gw freeLane owner aligned oldEdge oldPort edge port progs v
    pr.program.ScalarBound (max bound (max 1 pr.program.size)) := by
  let read := read₀ v ∘ Fin.cast (progs v).size
  exact stage_scalarBound (progs v).program old (intervals read) read (intervals_cover read)

end Packing.SewnField

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter Boundary GridHosts
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n g d copies T w : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order pos copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) =>
      copies*inputBlockWidth r n (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Good budget 0 (seedState S G d order pos copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    {nc : ℕ} (ids : Fin (tileCount (Fintype.card (Cube D)) d) ↪ Fin nc)
    (number : e.Entry → ℕ)
    (real : Wiring R r t pins link inner n Edge)
    (count : (fan S)^T*copies = R+1)
    (hp : (fieldSewParams real (Fintype.card (Cube D)) d).Valid)
local notation "axes" => Fintype.card (Cube D)
local notation "adm" => Good (S := S) (start := d+1) (P := Fin (tileCount axes d))
  (bits := fun _ => copies*inputBlockWidth r n axes d) (shape := boundary S (d+1)) (w := w) budget
local notation "leaf" => (Subtype.mk (seedState S G d order pos copies table words) good : Admissible adm 0)
local notation "src" => wiredSeedStatePrograms S W pos tag sites edges ports copies table words
local notation "dir" => C.privateSiteRows ids seeds
local notation "lastPorts" => Flat.portRows T (privatePorts S ids T)

variable (placed : (seedState S G d order pos copies table words).pack.layout =
      (wiredGrid real (Fintype.card (Cube D)) d order pos).groupedRepeat
        (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => inputBlockWidth r n (Fintype.card (Cube D)) d) order copies)

/-- The marked coordinates of every actual staged descriptor are bounded by the
propagated bank mass and the local sewn extent. The original fields are those
of the same physical seed replayed by the fixed selected machine. -/
theorem signedSewn_markedWords (hm : 0 < m) (mass : ℕ) (seed : SiteCap (seedState S G d order pos copies table words).route (wiredSeedStatePrograms S W pos tag sites edges ports copies table words).bankFields true mass)
    (q : (packHistory (Subtype.mk (seedState S G d order pos copies table words) good) C.machine.epoch T).Index) (v : ((packHistory leaf C.machine.epoch T).term q).val.pack.layout.Site) :
    let degree := Fintype.card (Direction axes)
    let cap₀ := seedBoxCapacity n r axes d degree
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    let bound := max (max 2 (max copies cap₀)) (coeff*(S.publicProgramFactor^T*mass+1))
    let pr := enrichedSewnPrograms real axes d order pos count C.machine leaf placed lastPorts hp q
      (C.machine.terminalPrivatePrograms dir number leaf src q) v
    pr.program.ScalarBound (max bound (max 1 pr.program.size)) := by
  intro degree cap₀ coeff bound pr
  have start := (wiredSeedStatePrograms_bounds S W pos tag sites edges ports copies table words 0).2.2
  have old := C.terminalPrivatePrograms_localScalars_of_extent ids seeds number leaf src hm mass (max 2 (max copies cap₀))
    seed start q v
  let state := ((packHistory leaf C.machine.epoch T).term q).val
  let network := (flattenPack T state.pack).layout
  let h := enrichedBlockHosts real axes d order pos count C.machine leaf placed q
  let tiles := tileCount axes d
  let block := inputBlockWidth r n axes d
  let room := gridRoom real (show 0<tiles from Fintype.card_pos)
  let lane := groupedLane real tiles Fintype.card_pos ((fan S)^T) copies count
  exact SewnField.sewnPrograms_marked network lane h.bundle (fun _ : FreeBlock R tiles => block)
    (freeLane hp.block room) h.groupOwner (h.groupAligned hp.block room) state.rows.edge lastPorts
    (FieldExport.mergedEdges (fieldSewParams real axes d) hp state.rows.edge) finProdFinEquiv.toEmbedding
    (C.machine.terminalPrivatePrograms dir number leaf src q) v bound old

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalDirectoryGuardedPaths

/-! # Reconstruction inside an addressed private cell directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.CoreDirectory

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries
open scoped Classical

variable {D n d blocks b h K s r : ℕ} {P J Param Gadget Hidden : Type} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} (B : CoreDirectory N n d blocks b h K r)

/-- The path guard of the actual addressed slot table, independent of where
the final tally is written. -/
abbrev Passing (table : N.Tables (Entry Param Gadget)) (x : Ports bits) (pos : TableEntry n b h K s → Gadget) :=
  {v : Path N B.cell n d blocks b h K s // pathTag N B.cell B.slot table x (fun _ => pos) v ≠ 0}

variable (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (widths : ∀ j, (B.programs (host j)).birth.work = mult j*(slabs j).stride)
    (num : Gadget ↪ ℕ) (hidden : BottomChoices slabs mult ≃ Hidden)
    (table : Hidden → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N B.edgeID B.portID B.programs (table (hidden z)) num
      (carryPred host (birthPredicate slabs mult z)))
    (legal : ∀ x, (B.programs x).birth.Local ∧ (B.programs x).program.Schema ∧ (B.programs x).program.RelativeBoxes)
    (x : Ports bits) (pos : TableEntry n b h K s → Gadget)

/-- Decode from the common named directory without expanding the public
route's gate or label computation. -/
noncomputable def guardedPathEquiv :
    {u : B.Route s × B.Bank // B.Guard x u} ≃ (Σ z : Hidden, B.Passing (table z) x pos) :=
  (pinnedGuardsEquiv N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot x B.owner (fun _ => [])).trans
    ((nativeCoreEquiv N B.cell B.siteID B.edgeID B.portID B.programs host slabs mult widths B.owners B.slot x
      num (fun z => table (hidden z)) model B.owner (fun _ => []) B.owner_site (fun i => (legal i).1)
      (fun i => (legal i).2.1) (fun i => (legal i).2.2) (fun _ => pos)).trans
        (Equiv.sigmaCongrLeft (β := fun z => B.Passing (table z) x pos) hidden))

/-- The retained work and physical route read back from one private bank,
with no evaluation of the finite-field reader or of any scalar. -/
def Reads (v : B.Route s × B.Bank) (z : Hidden) (path : Path N B.cell n d blocks b h K s) : Prop :=
  z = hidden (extractBottom N B.cell B.siteID (placedSize N B.programs) B.owners slabs mult
    (fun _ j => retainedLocation N B.programs host slabs mult widths j) v.1.val v.2) ∧
    path = rawPath N B.cell B.edgeID B.programs B.owners v.1.val v.2

/-- The recovered original and cube coordinates are the retained work prefix
and the routed slot/private-wire payload read from the source bank. -/
theorem guardedPathEquiv_reads (v : {u : B.Route s × B.Bank // B.Guard x u}) :
    let out := B.guardedPathEquiv host slabs mult widths num hidden table model legal x pos v
    out.1 = hidden (extractBottom N B.cell B.siteID (placedSize N B.programs) B.owners slabs mult
      (fun _ j => retainedLocation N B.programs host slabs mult widths j) v.val.1.val v.val.2) ∧
    out.2.val = rawPath N B.cell B.edgeID B.programs B.owners v.val.1.val v.val.2 := ⟨rfl,rfl⟩

end Cube.Physical.NativeAssignments.CoreDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedProfileHeader

/-! # The actual profile and cube declaration of a jointly prepared row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.CoreDirectory

open Crossing TeamContraction.JointHeader

variable {D n d blocks b h K s r : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    (B : CoreDirectory N n d blocks b h K r)

/-- The pinned selectors determine the unique physical cube declaration.
The preparation supplies its original profile verbatim. Each proposed report
claim subsequently overwrites the placeholder subtotal digits. -/
def issuedHeader {reserve dim digits : ℕ} (profile : Fin reserve → Bool) (v : B.Route s × B.Bank) :
    PositiveFields reserve n d (declarationCap n d blocks b h s) (r+1) dim digits :=
  ⟨profile,broadcast b s v.1.val.1,fun _ => false⟩

end Cube.Physical.NativeAssignments.CoreDirectory

end BorderVNP
end Computability
end OAI

end
