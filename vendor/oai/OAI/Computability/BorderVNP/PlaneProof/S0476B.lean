module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0466B
public import OAI.Computability.BorderVNP.PlaneProof.S0470
public import OAI.Computability.BorderVNP.PlaneProof.S0441B
public import OAI.Computability.BorderVNP.PlaneProof.S0413B
public import OAI.Computability.BorderVNP.PlaneProof.S0465
public import OAI.Computability.BorderVNP.PlaneProof.S0396
public import OAI.Computability.BorderVNP.PlaneProof.S0381
public import OAI.Computability.BorderVNP.PlaneProof.S0424

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeSupplementWords

/-! # The delivered host and report bits through the typed producer and descriptor patches -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM CellPacket.Supplement.Batch TypedTaskBuilder

/-- Each raw word of the live host-bank interval, including its already written report
tail, survives both the seven-word task producer and the native supplemental patch loop.
The reserved descriptor positions lie below the host bank and the merged counters,
compact task table and call directory lie above it. -/
theorem supplement_cell_word {w : ℕ} {Site : Type} (rows : CellControlRows.Layout)
    (old next : Memory w) (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ)
    (extra : ℕ → List CellSparse.Record) (room : rows.toLayout.Room (readings old) w)
    (image : readings next=rows.toLayout.published (readings old))
    (span : ∀ c < rows.cells, readings old (rows.sorted+rows.padded+(rows.stops+c))-readings old (rows.sorted+rows.padded+c)-1 =
      3*((placed c).parts.length+3))
    (bank stop : ℕ) (lo : rows.sorted+rows.padded ≤ bank ∧ rows.frame+91 ≤ bank)
    (hi : stop ≤ rows.merged ∧ stop ≤ rows.tasks ∧ stop ≤ rows.calls)
    {addr : ℕ} (mem : bank ≤ addr ∧ addr < stop) :
    let owned := produced rows (readings old) placed geom extra
    let count := rows.before (readings old) rows.cells
    written next (fun i => (owned i).cell) count addr = old addr := by
  intro owned count
  apply (preserve next _ (i:=0) (Nat.zero_le count) addr ?_).trans
  · apply Fin.ext
    change readings next addr = readings old addr
    rw [image,task_published_outside]
    change ¬((rows.tasks ≤ addr ∧ addr < _) ∨ (∃ c < rows.cells,addr=rows.calls+3*c) ∨ addr=rows.frame+90)
    rintro (⟨_,_⟩|⟨c,_,_⟩|_) <;> omega
  · intro i _ ix
    obtain ⟨merged,_,tail,_⟩ := produced_addresses rows (readings old) placed geom extra room ix span
    change (owned i).layout.merged=rows.merged+_ at merged
    change (owned i).layout.tail+12 < rows.sorted+rows.padded at tail
    change addr ≠ (owned i).layout.merged ∧ (_ ∨ (owned i).layout.tail+12 ≤ addr)
    exact ⟨by omega,Or.inr (by omega)⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenPreparedLeaf

/-! # Complete named read at every actually subdivided leaf

The public geometry and two width columns come from the selected width
preparation. The chronological tape is read at the very same installed
program. The named run uses the original port capacity throughout.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.PhysicalEpochs Inherited WorkWords FrozenTape EnrichedOuter SourcePath.NamedRun VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : Format) (t : ℕ) (ht : t<T)
variable (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start)) (wr : WidthRanges S start T w)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (c : Fin (fan S) → Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)
    (B : ℕ)

local notation3 (prettyPrint := false) "A" => C.atLevel t ht
local notation3 (prettyPrint := false) "port" => privatePorts S leaf t
local notation3 (prettyPrint := false) "p" => header.outer S start t
local notation3 (prettyPrint := false) "rows" => C.privateSiteRows leaf seeds t ht
local notation3 (prettyPrint := false) "fit" => wr.initial t ht
local notation3 (prettyPrint := false) "pre" => C.tapePre base t ht (prepHeader t header) fit
local notation3 (prettyPrint := false) "oldY" => fun i j => x (i,Sum.inl j)
local notation3 (prettyPrint := false) "flat" => ((A).epoch.run c).flat
local notation3 (prettyPrint := false) "pr" => (A).epoch.installedPrivatePrograms rows c old

private theorem pre_header_cast {np nq : ℕ} (eqn : np=nq) (a : WorkWords.Ports np) :
    (A).widthPre rfl (castHeader eqn a) fit = (A).widthPre rfl a fit := by
  subst nq
  rfl

/-- At inner depth zero both width columns, all physical geometry and the
full frozen tape are evaluated at each real selected child. -/
theorem tapePre_leafRead
    (child : ∀ i, Boundary.WidthReads (c i).val (old i) (fun j => x (i,.inl j)))
    (previous : ∀ i, (ProgramSchemas.epoch S start w base t).schema.Image (fun z => x (i,.inr z))
      ((c i).val.rows.site.trans Fin.valEmbedding) (fun v => (old i v).program))
    (portOK : ∀ i, (p).Reads (c i).val.pack.layout (c i).val.rows.site port)
    (small : (PortTable.mk _ leaf header).Widths bits w)
    (childCap : ∀ i, SiteCap (c i).val.route (old i).bankFields true B)
    (leafFit : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*B < 2^w) (one : 1 < 2^w) (i : Fin (fan S)) :
    NativeTape.Read p port (widthBudget S B) 0 (ProgramSchemas.stage S start w base t 0)
      (flat i) (pr i) (fun j => (pre).eval x (i,j)) := by
  let initial := (A).widthPre rfl p fit
  have same : (A).widthPre rfl (prepHeader t header) fit = initial :=
    pre_header_cast C t ht wr (input_port_count t) p
  have word : (fun j => (pre).eval x (i,.inl j)) = fun j => initial.eval (Function.uncurry oldY) (i,j) := by
    funext j
    exact (C.tapePre_width base t ht (prepHeader t header) fit x i j).trans
      (congrArg (fun f => Frame.eval f (Function.uncurry oldY) (i,j)) same)
  refine ⟨?_,C.tapePre_native_image base t ht header leaf seeds fit c old x i child (previous i) (portOK i)
    small childCap leafFit one⟩
  change WidthRead p port (widthBudget S B) 0 (flat i) (pr i) (fun j => (pre).eval x (i,.inl j))
  rw [word]
  refine ⟨(A).widthPre_assigned rfl p fit oldY c (fun j => (child j).geometry) i,?_,?_,?_⟩
  · exact fun b => (A).widthPre_covers rfl fit oldY rows c old p (fun j => (child j).geometry)
      (fun j => (child j).covers true) portOK (header.outer_widths leaf S start small t).fit
      ((A).widthPre_room rows c old childCap leafFit) i b
  · exact (A).widthPre_ports rows c p portOK i
  · have capacity := (A).epoch.installedPrivatePrograms_bank_within rows c old true B childCap i
    exact fun tile => (capacity tile).trans (by simp only [widthBudget,pow_zero,one_mul]; rfl)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNativeInputs

/-! # Actual child wires, clipping operands and normalized old incidence fields of the joint native node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.DirectoryCircuit Packing.CellAddressCircuit
open Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (S : Format) (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
local notation3 (prettyPrint := false) "A" i => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
  (path.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "geo" j => path.StatePins last high V E w j
local notation3 (prettyPrint := false) "ww" j => WithWidths (geo j) (V j) w
local notation3 (prettyPrint := false) "child" => S.Output (geo i.val) (V i.val) w w
local notation3 (prettyPrint := false) "input" => ((Fin k × child) ⊕ Words (A i) e.count w)
local notation3 (prettyPrint := false) "O" => r.operands i
local notation3 (prettyPrint := false) "ctx" => Shared.Context input (O).Pin (ww (i.val+1)) (k*E i.val) w
local notation3 (prettyPrint := false) "oldHeader" => header.nested k V i.val
local notation3 (prettyPrint := false) "nextHeader" => (oldHeader).parallel k (V i.val)
variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)
variable (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)
    (y : Fin k → S.Output (path.StatePins last high V E w i.val) (V i.val) w w → Bool) (next : Frame
      ((Fin k × S.Output (path.StatePins last high V E w i.val) (V i.val) w w) ⊕
        Words (ProgramSchemas.Seeds path last high i) e.count w)
      (WithWidths (path.StatePins last high V E w (i.val+1)) (V (i.val+1)) w ⊕ Unit))
    (bound : ℕ → ℕ) (previous : ∀ j, Read header leaf bound i.val S (c j) (old j) (y j))
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "p" => raw (fun j => (c j).val.placed)
local notation3 (prettyPrint := false) "site" => parallelName (fun j => (c j).val.names.sites)
local notation3 (prettyPrint := false) "slot" => (st).slot.trans (finCongr (r.installed i c).capacity).toEmbedding
local notation3 (prettyPrint := false) "port" => Parallel.nestedPorts k leaf (i.val+1)
local notation3 (prettyPrint := false) "words" => (fun z : Fin k × geo i.val => (c z.1).val.words z.2)
local notation3 (prettyPrint := false) "basePin" => geoPin (path := path) (last := last) (high := high)
  (V := V) (E := E) (w := w) (k := k) i S

/-- Canonical old child arrays and actual histogram words used in the physical node. -/
noncomputable def assignment : input → Bool :=
  Sum.elim (fun z => y z.1 z.2) (NamedReceipt.word (st) (r.fits i c) q)

local notation3 (prettyPrint := false) "a₀" => assignment r i S c q y
local notation3 (prettyPrint := false) "x" => (sourceWith r i S next).eval a₀
local notation3 (prettyPrint := false) "x₀" => (Shared.front (O) basePin next).eval a₀

include previous in
/-- The projection used by the selected front reads exactly the child's certified geometric output. -/
theorem input_geometry : a₀ ∘ basePin = words := funext fun z => congrFun (previous z.1).widths.geometry z.2

include previous in
/-- The complete shared input contains the very selected population frame for these true children. -/
theorem selected_image : x ∘ Shared.selected = (O).frame.eval words := by
  have hg := input_geometry r i S header leaf c q old y bound previous
  funext z
  exact (Shared.source_selected (O) basePin next a₀ z).trans (congrArg (fun u => (O).frame.eval u z) hg)

include previous in
/-- The native pre-stage has one represented old endpoint directory. All old
holes now read as zero-width rows, including those with an arbitrary unused
population width in the measured frame. -/
theorem old_endpoints (base : (PortTable.mk np leaf header).Widths bits w) :
    Views.EndpointData (p).layout (oldFields r i S header rect fits) site slot port x := by
  have hg := input_geometry r i S header leaf c q old y bound previous
  have read : x₀ ∘ Shared.operand = (O).frame.eval words := by
    funext z
    change (Shared.front (O) basePin next).eval a₀ (.inr (.inl z)) = _
    simp only [Shared.front,Frame.withInput_eval_inr,parallelFrame_eval_inl,Frame.subst_eval]
    have h := funext fun u => Frame.initial_eval basePin a₀ u
    rw [show (Frame.initial basePin).eval a₀ = a₀ ∘ basePin from h,hg]
  obtain ⟨_,dummy,ready⟩ := r.frozen_ready i c Shared.operand x₀ read
  let oldPorts := Parallel.nestedPorts k leaf i.val
  have widths₀ := header.nested_widths leaf k V base i.val
  have before := Ports.raw_parallel (fun j => (c j).val.placed) (fun j => (c j).val.names.sites) oldPorts oldHeader
    (fun j => (previous j).widths.ports) widths₀
  have got := OldFields.represented (mapPins Shared.operand (O).pop) (mapColumns Shared.operand (O).col)
    (rawFit e (rect i) (fits i))
    (nextHeader).host (nextHeader).width e p (st).bin (st).positive (O).code (r.directorySeed i) site slot port
    dummy x₀ ready before.attach before.size (widths₀.parallel k (V i.val)).fit before.hole
  have mask : x = (OldFields.frame (mapPins Shared.operand (O).pop) (mapColumns Shared.operand (O).col)).eval x₀ := by
    funext z; exact Frame.subst_eval _ _ _ _
  rw [mask]
  exact got

include previous in
/-- On these actual inputs the selected counts give both the measured block
number and the separate multiplicity of each entry of the true histogram. -/
theorem count_words (a : A i) (u : Option (Fin e.count)) :
    value (fun j => (operands r i S hm).counts.eval x (a,u,j)) = u.elim ((st).matched a) (q a).val := by
  have read := selected_image r i S header leaf c q old y next bound previous
  obtain ⟨perm,_,ready⟩ := r.frozen_ready i c Shared.selected x read
  have mul : 0 < widthMultiplier e := by unfold widthMultiplier; omega
  have hits := (operands r i S hm).histogram (p).layout (st).bin slot x ready.population
    (fun b => (Nat.le_mul_of_pos_left _ mul).trans_lt (ready.room b))
  cases u with
  | none => simpa only [Option.elim_none,Stage.matched_eq,perm] using hits.1 a
  | some u =>
    have eqn : (fun j => (operands r i S hm).counts.eval x (a,some u,j)) =
        fun j => NamedReceipt.word (st) (r.fits i c) q (a,u,j) := by
      funext j
      exact (hits.2 a u j).trans (Shared.source_input (O) basePin next a₀ (.inr (a,u,j)))
    rw [eqn]
    exact (NamedReceipt.word_value (st) (r.fits i c) q a u).symm

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalSignedRows

/-! # Canonical signed terminal rows on the selected native profile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicCapacity Shortening.PreparedBins
open BorderVNP.Epoch BorderVNP.Epoch.Round Packing TeamContraction ParseBatch
open Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts Diagonal.ExternalSew.RowTrace
open EnrichedOuter EnrichedOuter.Boundary TerminalCells Inherited.WorkWords
open VPVNP VPVNP.BurstRAM VPVNP.VerifierNetwork RoutingISA GeometryFrameEncoding DiagonalResidueRAM
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n copies w T start : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes d : ℕ) (order : Fin (tileCount axes d) ≃ (Fin axes → Deck (d+2)))
    (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    (C : Compiled (fun _ : Fin (tileCount axes d) => copies*inputBlockWidth r n axes d) deep budget cap w)

local notation "tiles" => tileCount axes d
local notation "block" => inputBlockWidth r n axes d
local notation "sh" => boundaryShape S start T
local notation "offs" => flatOffset (compiledOffset S start) T

variable (leaf : Admissible (Good (S := S) (start := start) (shape := boundaryShape S start) (w := w)
    (bits := fun _ : Fin (tileCount axes d) => copies*inputBlockWidth r n axes d) budget) 0)
    (installed : leaf.val.pack.layout = (DeckGrid.wiredGrid G axes d order position).groupedRepeat
      (fun _ : Fin (tileCount axes d) => inputBlockWidth r n axes d) order copies)
    (leafRows : ∀ a : Fin (tileCount axes d), (leaf.val.rows.site (leaf.val.pack.layout.attach a)).val = a.val)
    {X : Type} [Fintype X] (base : VerifierNetwork.Frame X (Pins S start (boundaryShape S start) w 0)) (x : X → Bool)
    (initial : base.eval x = leaf.val.words) {b cells reserve : ℕ}
    (widths : ℕ → ℕ) (ord : ∀ j, Machine.Guess S start (fun _ _ => w) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation "Γ" => (X ⊕ Fin reserve) ⊕ Pins S start (boundaryShape S start) w T

variable {np : ℕ} (header : Inherited.WorkWords.Ports np) (port : Fin (tileCount axes d) ↪ Fin np)
    (ranges : WidthRanges S start T w)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (entry : e.Entry → ℕ) (B₀ : ℕ)
    (widthBase : VerifierNetwork.Frame X (OuterWidthPins S start (boundaryShape S start) w 0))
    (old : Inherited.Site.Programs leaf.val.pack.layout)
    (small : (PortTable.mk np port header).Widths (fun _ : Fin (tileCount axes d) => copies*inputBlockWidth r n axes d) w)
    (room : 2*(S.publicProgramFactor^T*B₀)<2^w) (basePorts : header.Reads leaf.val.pack.layout leaf.val.rows.site port)
    (baseCap : PhysicalEpochs.SiteCap leaf.val.route old.bankFields true B₀)
    (baseRead : WidthReads leaf.val old (widthBase.eval x))

include leafRows small room basePorts baseCap baseRead in
set_option maxHeartbeats 1600000 in
/-- The signed terminal's true sewn endpoints, cell owners, cable widths,
and retained pre-sew program extents are read on the same
native profile word. The surviving site row numbers are those in the
physical original-grid directory. These extents are the work inputs to
the final incidence scan that prepares the sewn site programs. -/
theorem compiledSigned_retained_fields (count : (fan S)^T*copies = R+1)
    (number : (Cube D → Deck (EnrichedOuter.depth S start T+1)) ≃ Fin cells)
    (vf : (sh).sites ≤ 2^w) (cf : cells ≤ 2^b) (blockPos : 0 < block) (blockSmall : block ≤ link)
    (wordFit : copies*block < 2^w)
    (q : (packHistory leaf C.machine.epoch T).Index) :
    let s := ((packHistory leaf C.machine.epoch T).term q).val
    let p : FieldExport.Params := ⟨R,r,G.program.length+t,link,block,tiles⟩
    let hp : p.Valid := ⟨blockPos,blockSmall,gridRoom G Fintype.card_pos⟩
    let word := (C.machine.nativeCode leaf base x initial widths ord fit q).val
    let hist := compile C.machine.steps T le_rfl (repeatLeaf (fan S) base T)
    let y := Sum.elim (Sum.elim x word) (fun j => hist.eval
      (Sum.elim x (readProfile (broadcastOrder (fan S) widths ord T) fit word)) (.inl j))
    let F := TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := Fintype.card (Cube D))
      (d := EnrichedOuter.depth S start T) (E := (sh).edges) vf cf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*block)
    let aux := C.nativeWidthColumn header ranges widthBase widths ord fit true
    let size := fun v => (C.machine.terminalPrivatePrograms (C.privateSiteRows port seeds) entry leaf old q v).program.size
    let source := boundFrame (factorEnum D) number cf (VerifierNetwork.Frame.initial Sum.inr) aux
    CellAddressPhysical.Represents (enrichedSewnLayout G axes d order position count C.machine leaf installed q)
        (fun v => number (reduceMove (EnrichedOuter.depth S start T) (s.route.origin v))) size s.rows.site
        (FieldExport.mergedEdges p hp s.rows.edge) finProdFinEquiv.toEmbedding (FieldExport.fields F p (attachedName offs copies))
        ((FieldExport.withSewnFields source).eval y) := by
  intro s p hp word hist y F aux size source
  let N := flattenPack T s.pack
  have cover : Covers s.rows.site size aux y := C.terminal_native_widths header ranges widthBase widths ord fit port seeds
    entry B₀ x leaf old base initial small room basePorts baseCap baseRead q true _
  let routePins := VerifierNetwork.Frame.initial (Sum.inr : Pins S start (boundaryShape S start) w T → Γ)
  have read : routePins.eval y = s.words := by
    have projected : routePins.eval y = output C.machine.steps T le_rfl (repeatLeaf (fan S) base T) x
        (readProfile (broadcastOrder (fan S) widths ord T) fit word) := by funext j; simp [routePins,y,hist,output]
    exact projected.trans (C.machine.nativeCode_state leaf base x initial widths ord fit q)
  have names (z : Fin ((fan S)^T) × Fin tiles) : (s.rows.site (N.layout.attach z)).val = offs z.1+z.2.val :=
    compiledPack_gridRow C leaf leafRows T le_rfl q z
  have old := route_represents (factorEnum D) number N s.route.flatten s.rows.flatten s.dummy
    finProdFinEquiv.toEmbedding vf cf (groupRow offs) (fun _ => copies*block)
    (fun z => (groupRow_pair offs z).trans (names z).symm) (fun _ => rfl) (fun _ => wordFit)
    (fun i hi => (hi ⟨finProdFinEquiv.symm i,finProdFinEquiv.apply_symm_apply i⟩).elim)
    routePins aux y (read.symm ▸ ((packHistory leaf C.machine.epoch T).term q).property.ready.flatten)
    size cover.live cover.hole
  let hosts := enrichedBlockHosts G axes d order position count C.machine leaf installed q
  have named (u : Fin (R+1)) (i : ℕ) (hi : i < tiles) :
      attachedName offs copies u.val i = (F.sites (s.rows.site (hosts.host (u,i)))).val := by
    have h := attached_name G Fintype.card_pos count N.layout s.rows.site offs names u i hi
    rw [enrichedBlockHosts_attached G axes d order position count C.machine leaf installed q] at h
    exact h
  have copiesPos : 0 < copies := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at count; omega)
  exact FieldExport.frame_represents p hp N.layout (groupedLane G tiles Fintype.card_pos ((fan S)^T) copies count)
    hosts _ size s.rows.site s.rows.edge finProdFinEquiv.toEmbedding F source y old (attachedName offs copies) named
    ((Nat.le_mul_of_pos_left _ copiesPos).trans_lt wordFit)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end
