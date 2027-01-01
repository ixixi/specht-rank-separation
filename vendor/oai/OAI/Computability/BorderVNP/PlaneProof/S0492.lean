module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0487
public import OAI.Computability.BorderVNP.PlaneProof.S0447B
public import OAI.Computability.BorderVNP.PlaneProof.S0460
public import OAI.Computability.BorderVNP.PlaneProof.S0486
public import OAI.Computability.BorderVNP.PlaneProof.S0481B
public import OAI.Computability.BorderVNP.PlaneProof.S0115
public import OAI.Computability.BorderVNP.PlaneProof.S0314
public import OAI.Computability.BorderVNP.PlaneProof.S0487B
public import OAI.Computability.BorderVNP.PlaneProof.S0482

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockArgumentVisits

/-! # Chronological clock of the arguments stage after report emission

The sparse public directory, owned task producer, and three consecutive
argument writers run on successive physical memories. Their combined
charge also includes the word lengths published for the following private
calls, whether or not those calls eventually succeed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CellSparse CompactMachine
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0444 (bounded_cost)

variable {w : ℕ}

/-- The two consecutive public array layouts read by the fragment emitter
and stable bucket after the reports have been placed. -/
structure FragmentDirectoryInput (pub : Arg → Word w) (m : Memory w) where
  /-- The three input scans and their common output bank. -/
  layout : FragmentRows.Layout
  /-- The stable per-cell bucketing arrays. -/
  bucket : FragmentBucket.Layout
  /-- Address of the indirect scalar control table. -/
  control : ℕ
  /-- Actual frame words consumed by the emitter. -/
  loaded : layout=FragmentRows.Layout.fromFrame (readings pub 0) (readings m)
  /-- All source intervals and quadruple destinations fit. -/
  fit : layout.Fits w (readings m)
  /-- The stable sort reads the emitter's output base. -/
  base : bucket.quads=layout.quads
  /-- Its row count is precisely the number of emitted quadruples. -/
  rows : bucket.rows=(layout.stream (readings m)).length
  /-- Both programs use the same number of cell bins. -/
  cells : bucket.cells=layout.cells
  /-- The occupied sort inputs and output bins are disjoint. -/
  room : bucket.Fits w
  /-- The stable sort's inputs are loaded from the post-emission memory. -/
  header : bucket.Header (readings pub 0) control (layout.image (readings m))
  /-- The frame operand for the indirect control address fits. -/
  frame : readings pub 0+92 < 2^w
  /-- Every scalar input to the bucket pass fits. -/
  controlRoom : control+33 < 2^w

/-- Source rows and physical reservations for the supplemental, exterior
and typed passes. The compressed word memory is their intermediate native
image, before the last initializer. -/
structure SparseCallInput (pub : Arg → Word w) (m : Memory w) where
  /-- Seven-word task table. -/
  table : ℕ
  /-- Four-word supplemental controls. -/
  controls : ℕ
  /-- Number of tasks owned by this processor. -/
  count : ℕ
  /-- Input length determining the private burst cap. -/
  n : ℕ
  /-- The supplemental section of each compact row. -/
  merge : ℕ → CellPacket.Supplement.Batch.Cell
  /-- Addressable root frame and indirect supplemental pointer. -/
  frame : (pub 0).val+92 < 2^w
  /-- Indirect control row pointer fits. -/
  pointer : readings m ((pub 0).val+92)+11 < 2^w
  /-- The compact task count comes from the published owner scan. -/
  length : readings m ((pub 0).val+90)=count
  /-- The root frame addresses the original task table. -/
  base : readings m ((pub 0).val+89)=table
  /-- The indirect control table addresses the supplemental rows. -/
  indirect : readings m (readings m ((pub 0).val+92)+11)=controls
  /-- Seven words per owned task. -/
  taskRoom : table+7*count ≤ 2^w
  /-- Four control words per owned task. -/
  controlRoom : controls+4*count ≤ 2^w
  /-- The initial supplemental descriptor, sidecar counts and live sources. -/
  source : ∀ i < count, CellPacket.Supplement.Batch.Stored (merge i) table controls i m ∧
    CellPacket.Supplement.Batch.Room (merge i) w
  /-- Earlier supplemental writes preserve every later supplemental source. -/
  apart : ∀ i < count, ∀ j < i, ∀ a ∈ (merge i).sources table controls i, (merge j).Outside a
  /-- Address and length of the occupied sparse tables. -/
  layout : SparseExterior.Layout
  /-- Actual occupied spans and report tails. -/
  owned : ℕ → SparseExterior.Owned
  /-- The sparse writer shares the processor's root frame. -/
  root : (pub 0).val=layout.frame
  /-- Its last indirect scalar operand fits. -/
  header : layout.control+36 < 2^w
  /-- The real task and bucket pointers survive the preceding descriptor pass. -/
  loaded : layout.Loaded (readings (CellPacket.Supplement.Batch.written m merge count))
  /-- The addressed live bits, report tail and destinations satisfy the sparse writer. -/
  initial : ∀ i < layout.count, (owned i).Initial layout i (CellPacket.Supplement.Batch.written m merge count)
  /-- Earlier sparse writes preserve every later sparse source. -/
  independent : ∀ i < layout.count, ∀ j < i, ∀ a, (owned i).Source layout i a → (owned j).Outside layout j a
  /-- Real word memory after writing the encoded exterior and updating the pointers. -/
  compressed : Memory w
  /-- Exact native postimage of the two preceding passes. -/
  image : readings compressed=SparseExterior.written layout owned (readings (CellPacket.Supplement.Batch.written m merge count))
    layout.count
  /-- Typed task contents in the resulting physical memory. -/
  tasks : ℕ → TypedBatch.Task
  /-- Compact physical arguments named by the published call directory. -/
  cells : ℕ → CellInput
  /-- The final initializer reads these compacted sources and publishes their bursts. -/
  typed : TypedDirectoryInput pub compressed table count n tasks cells

private abbrev fragmentProgram : Code := .seq FragmentRows.program FragmentBucket.program
private abbrev sparseProgram : Code := .block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]

/-- The three successive native returns that comprise the actual arguments stage. -/
abbrev ArgumentVisits (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  Σ first : Returns fragmentProgram pub mac s m,
  Σ second : Returns TypedTaskBuilder.program pub mac first.val.2.1 first.val.2.2,
    Returns sparseProgram pub mac second.val.2.1 second.val.2.2

/-- Every actual return splits at the emitter/bucket and typed task producer boundaries. -/
noncomputable def argumentVisitsEquiv (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :
    ArgumentVisits pub mac s m ≃ Returns SignedPrep.arguments pub mac s m := by
  let a := [FragmentRows.program,FragmentBucket.program]
  let b := [TypedTaskBuilder.program,CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]
  exact (Equiv.sigmaCongrRight fun f : Returns fragmentProgram pub mac s m =>
    seqReturnEquiv TypedTaskBuilder.program sparseProgram pub mac f.val.2.1 f.val.2.2).trans
    ((seqReturnEquiv (.block a) (.block b) pub mac s m).trans
      (Equiv.subtypeEquivRight fun _ => (Runs.block_append_iff (a:=a) (b:=b) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).symm))

/-- Concatenation of the native events and the actual final bank and memory. -/
theorem argumentVisitsEquiv_val (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (v : ArgumentVisits pub mac s m) : (argumentVisitsEquiv pub mac s m v).val=
      (v.1.val.1++(v.2.1.val.1++v.2.2.val.1),v.2.2.val.2) := rfl

/-- The complete native argument return fits its three real loop allowances
and already pays for the private probes in its resulting call directory. -/
theorem arguments_source_charge {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m}
    (x : Returns SignedPrep.arguments pub mac s m) (fr : FragmentDirectoryInput pub m) :
    let parts := (argumentVisitsEquiv pub mac s m).symm x
    ∀ (b : TypedTaskBuilder.Layout), (pub 0).val=b.frame → b.Fields (readings parts.1.val.2.2) →
      b.Room (readings parts.1.val.2.2) w → ∀ src : SparseCallInput pub parts.2.1.val.2.2,
      traceCost x.val.1+privateDirectoryTicks pub x.val.2.2 ≤ fragmentDirectoryTicks fr.layout (readings m)+
        (TypedTaskBuilder.setup.slots+b.cells*(TypedTaskBuilder.body.slots+1)+2)+
        sparseCallTicks src.layout src.owned src.tasks (Frame.ofMemory pub src.compressed) x.val.2.2 src.count := by
  intro parts b fp fields room src
  have fragment := fragmentDirectory_return (fragmentDirectory_run pub mac s m fr.layout fr.bucket fr.control fr.loaded fr.fit
    fr.base fr.rows fr.cells fr.room fr.header fr.frame fr.controlRoom) parts.1.property
  have builder := bounded_cost parts.2.1.property (by decide) (TypedTaskBuilder.program_run pub mac parts.1.val.2.1
    parts.1.val.2.2 b fp fields room)
  have tail := sparse_preparedDirectory_charge src.merge src.frame src.pointer src.length src.base src.indirect src.taskRoom
    src.controlRoom src.source src.apart src.layout src.owned src.tasks src.cells src.root src.header src.loaded src.initial
    src.independent src.compressed src.image src.typed parts.2.2.property
  have same := argumentVisitsEquiv_val pub mac s m parts
  rw [show argumentVisitsEquiv pub mac s m parts=x from Equiv.apply_symm_apply ..] at same
  rw [same]
  simp only [Transmission.cost_append]
  omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNativeInnerProjection

/-! # Geometry and guard projection for the selected inner steps

The same histogram bits pass to the named node after forgetting the
immutable tape and width columns. This holds for arbitrary child tables and
arbitrary profile words, including profiles rejected by a child or parent.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows
open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes) (base : Format)
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (edgeRect : ∀ i : Fin b, E (i.val+1) = edgeCapacity e (k*E i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w) (hm : 0 < m)
local notation3 (prettyPrint := false) "fmt" j => ProgramSchemas.inner src last high k E np w base j
local notation3 (prettyPrint := false) "geo" j => src.StatePins last high V E w j
local notation3 (prettyPrint := false) "pins" j => Format.Output (fmt j) (geo j) (V j) w w
local notation3 (prettyPrint := false) "guesses" => Pin (Cube D) (fun i => (src.pattern i).bins.Bin)
  (src.asPath.depth last high) e.count (fun _ => w)

private theorem cast_geometry {F G : Format} (same : F = G) {X : Type} {v w : ℕ} (z : X) :
    cast (congrArg (fun S : Format => S.Output X v w w) same) (.inl (.inl z)) = .inl (.inl z) := by
  cases same
  rfl

private theorem scheduled_projection {k v v' w : ℕ} {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    (prior next actual : Format) (same : next = actual) (pin : Y → B)
    (kernel : Frame ((Fin k × prior.Output A v w w) ⊕ Y) (actual.Output X v' w w ⊕ Unit))
    (node : Frame ((Fin k × A) ⊕ Y) (X ⊕ Unit))
    (hnode : ∀ (y : Fin k → prior.Output A v w w → Bool) (g : Y → Bool),
      (∀ z : X, kernel.eval (Sum.elim (fun z => y z.1 z.2) g) (.inl (.inl (.inl z))) =
        node.eval (Sum.elim (fun z => y z.1 (.inl (.inl z.2))) g) (.inl z)) ∧
      kernel.eval (Sum.elim (fun z => y z.1 z.2) g) (.inr ()) =
        node.eval (Sum.elim (fun z => y z.1 (.inl (.inl z.2))) g) (.inr ()))
    (x : (Fin k × prior.Output A v w w) ⊕ B → Bool) (result : X ⊕ Unit) :
    let back := cast (congrArg (fun F : Format => F.Output X v' w w) same)
    (scheduled kernel pin back).eval x (Sum.map (fun z => .inl (.inl z)) id result) =
    (scheduled node pin id).eval (x ∘ Sum.map (Prod.map id (fun z => .inl (.inl z))) id) result := by
  intro back
  let y := fun (a : Fin k) (z : prior.Output A v w w) => x (.inl (a,z))
  let g := fun z : B => x (.inr z)
  let child := fun z : Fin k × A => y z.1 (.inl (.inl z.2))
  have aug := scheduled_eval kernel pin back (fun z : Fin k × prior.Output A v w w => y z.1 z.2) g
  have orig := scheduled_eval node pin id child g
  have xsplit : Sum.elim (fun z : Fin k × prior.Output A v w w => y z.1 z.2) g = x := by funext z; cases z <;> rfl
  have plain : Sum.elim child g = x ∘ Sum.map (Prod.map id (fun z : A => .inl (.inl z))) id := by
    funext z; cases z <;> rfl
  rw [xsplit] at aug
  rw [plain] at orig
  rw [aug, orig]
  cases result with
  | inl z =>
    change kernel.eval _ (.inl (back (.inl (.inl z)))) = node.eval _ (.inl z)
    rw [show back (.inl (.inl z)) = .inl (.inl z) from cast_geometry same z]
    exact (hnode y (g ∘ pin)).1 z
  | inr z =>
    cases z
    exact (hnode y (g ∘ pin)).2

/-- Both geometry and the validity bit of a scheduled inner tape node agree
with the original named kernel for every assignment of its child and count pins. -/
theorem steps_project : StepsProject (fun _ z => .inl (.inl z))
    (steps r base header leaf rect edgeRect fits hm) (src.namedKernels last high V E w nodes) := by
  intro j hj x result
  let i : Fin b := ⟨j,hj⟩
  exact scheduled_projection (fmt j) (fmt (j+1)) _ (ProgramSchemas.inner_next src last high k E np w base i)
    (pinEquiv (I := Cube D) (B := fun t => (src.pattern t).bins.Bin)
      (depth := src.asPath.depth last high) (e := e) (fun _ => w) i)
    (node r i (fmt j) header leaf rect edgeRect fits hm) (nodes i)
    (fun y g => ⟨node_geometry r i (fmt j) header leaf rect edgeRect fits hm y g,
      node_guard r i (fmt j) header leaf rect edgeRect fits hm y g⟩) x result

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape ProgramSchemas EnrichedOuter SourcePath.NamedRun
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

private theorem resize_project {k b a c : ℕ} (h : a=c) (W : ℕ → ℕ → Type) {V G : ℕ → Type}
    [∀ p i, Fintype (W p i)] [∀ i, Fintype (V i)] [∀ i, Fintype (G i)]
    (pick : ∀ p i, V i → W p i) {f : Steps k b (W a) G} {plain : Steps k b V G}
    (project : StepsProject (pick a) f plain) :
    StepsProject (pick c) (resizeSteps h W G f) plain := by
  subst c
  exact project

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap w)
    (base : Format) (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start)) (wr : WidthRanges S start T w) (hm : 0 < m)
    (t : ℕ) (ht : t<T)
local notation3 (prettyPrint := false) "high" => S.high (offset S start t)
local notation3 (prettyPrint := false) "beginFmt" => installed S start w t (epoch S start w base t)
local notation3 (prettyPrint := false) "geo" j => S.source.StatePins S.last high (fun i => (before S start t i).sites)
  (fun i => (before S start t i).edges) w j
local notation3 (prettyPrint := false) "fmt(" p "," j ")" => inner S.source S.last high S.fanIn (fun i => (before S start t i).edges) p w beginFmt j
local notation3 (prettyPrint := false) "state(" p "," j ")" => (fmt(p,j)).Output (geo j) (before S start t j).sites w w

/-- The inner tape stages of the selected machine preserve the original
geometric states and guard on every histogram assignment, through the actual
transport to the public port numbering. -/
theorem stageSteps_project :
    StepsProject (fun _ z => .inl (.inl z)) (R.stageSteps base header leaf wr hm t ht)
      (R.machine t ht).step := by
  exact resize_project (input_port_count (S := S) (start := start) t) (fun p j => state(p,j))
    (fun _ _ z => .inl (.inl z))
    (NativeTape.steps_project (R.atLevel t ht).program beginFmt (header.outer S start t) (privatePorts S leaf t)
      (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeTimedReaderSites

/-! # The broadcast-mode identity on the chosen reader's joint literal itself -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamScales TeamSite
open Branch Crossing MvPolynomial TeamContraction TeamContraction.ProcessorSlots
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {common : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch common} [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
variable {R r mult tally w pins n e m g : ℕ} {Q Γ : Type} [Fintype Q] {α ξ : ℝ}
variable (reader : ChosenReader chart (R+1) r mult tally w pins)
variable (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
local notation "P" => Code.program (withStartup eval)
local notation "physical" => TimedProcessor.machine P lib mark
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pins
local notation "l" => link ξ (R+1) n
local notation "a" => freeWidth physical α 32 64 r w n
local notation "off" => adviceOffsetWith physical r 32 64 w n
variable (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark) ((withStartup eval).slots+1) 64 32 α ξ r n R w e)
variable (L : Routing.WireLayout (R+1) r (link ξ (R+1) n))
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=64) physical a l L.header
variable (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word w)
local notation "place" => fun u : Fin (R+1) => ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "pack" => fun u : Fin (R+1) => reader.packetAt (place u)
variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1800000 in
/-- The site's actual startup data, including the two boot/geometry stripes and the
private half-literal of the stored directory, is the very wiring in the native mode sum. -/
theorem ChosenReader.sewn_startup_modes (modes : AllocatedPacketModes eval lib mark geo L.header reader.packetBitCount pack)
    (extra : Fin (R+1) → Arg → Word w) (regs : Fin (R+1) → Bank w)
    (advice : Fin (R+1) → Fin r → Bool) (free : Fin (R+1) → Fin r → Fin a → Bool)
    (pin : Fin indexWidth → Bool) :
    let S := TimedProcessor.scaleData P lib mark geo extra regs advice free
    let T := reader.startupSitesWith physical P S place geo.fits D boot geom bootBits geomBits strings L.header
    let G := wiringWith physical P T indexWidth l n e geo.fits
    let args := fun u => (arena).unitAddresses off (pack u)
    signedContraction G.slot pin =
      (if pin=(pack 0).reference then 1 else 0) +
      ∑ ext, ∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib (n^25+1))
        T.publicWords T.registers args pin (ticks ξ r n) (TeamScales.width n (1/2)) (n^25) ext u := by
  intro S T G args
  have banks : (fun u => (reader.siteOperandsWith physical P S place geo.fits L.header u).bank (extra u)) =
      fun u => ((arena).operands u off (pack u)).bank (extra u) := by
    funext u
    rw [reader.siteOperands_arenaWith physical P S geo.fits valuation entry totals extension L u]
  let pub := fun u => ((arena).operands u off (pack u)).bank (extra u)
  have publicEq : T.publicWords = pub := banks
  let chosen := TimedProcessor.scaleData P lib mark geo pub regs (fun _ _ => false) T.free
  have same : T = chosen.withPacket pack :=
    congrArg (fun words => { T with publicWords := words }) publicEq
  rw [show G = wiringWith physical P (chosen.withPacket pack) indexWidth l n e geo.fits from
    congrArg (fun data => wiringWith physical P data indexWidth l n e geo.fits) same,publicEq]
  exact modes extra regs T.free pin

set_option maxRecDepth 3500 in
/-- On precisely the same jointly installed site, every packet fits and its unit
time is charged. The positive product vanishes for each malformed exterior wire. -/
theorem ChosenReader.sewn_startup_checks
    (ready : AllocatedPacketReady eval lib mark geo L.header reader.packetBitCount pack)
    (rejects : AllocatedPacketRejects eval lib mark geo L.header reader.packetBitCount pack)
    (extra : Fin (R+1) → Arg → Word w) (regs : Fin (R+1) → Bank w)
    (advice : Fin (R+1) → Fin r → Bool) (free : Fin (R+1) → Fin r → Fin a → Bool) :
    let S := TimedProcessor.scaleData P lib mark geo extra regs advice free
    let T := reader.startupSitesWith physical P S place geo.fits D boot geom bootBits geomBits strings L.header
    let G := wiringWith physical P T indexWidth l n e geo.fits
    let args := fun u => (arena).unitAddresses off (pack u)
    (∀ u, let addr := args u
      addr.Fitted G u (pack u) (T.publicWords u) off ∧
      packetUnitBudget addr.advice.count w (G.transferFrame u addr.header addr.dst)
        (G.pinLayout u addr.ibase addr.hbase addr.starbase) ≤ T.limit.val) ∧
    ∀ (pin : Fin indexWidth → Bool) ext, ¬ PositiveExterior G args pin w ext →
      (∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib (n^25+1))
        T.publicWords T.registers args pin T.limit.val T.burst.val (n^25) ext u) = 0 := by
  intro S T G args
  have words : T.publicWords = fun u => ((arena).operands u off (pack u)).bank (extra u) := by
    funext u
    change (reader.siteOperandsWith physical P S place geo.fits L.header u).bank (extra u) = _
    rw [reader.siteOperands_arenaWith physical P S geo.fits valuation entry totals extension L u]
  refine ⟨?_,rejects T extra words rfl⟩
  intro u
  rw [words]
  exact ready T extra u

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorOwnedFactors

/-! # The local evaluation of a genuinely returned owned-group assignment

At a passing physical padding assignment, the four public opening stages
have one exact RAM endpoint. The remaining native paths are indexed by the
field-label reports of its owned cells. At that endpoint the source cube
entries are those of the original assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube CellPacket.Supplement
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F] {w n b h K s : ℕ}
variable (pub : Arg → Word w) (N : ℕ) (bank : Bank w) (mem : Memory w)
variable (H : OpenSuffix.Inputs) (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
variable (a : CubeArena.Layout) (reserved : DiagonalTallyAllocation.BeforeTasks) (deckEnd : ℕ)
variable (Y : CubePacket.Inputs n b h K s F) (original : CubePacket.Prepared Y pub mem)
variable (report : Reports.Layout) (rows : List Reports.Row) (tasks : TypedTaskBuilder.Layout)
variable (supp : ℕ → Batch.Cell) (count controls : ℕ)
variable (openPlace : OpenSuffix.Placement H a reserved (pub 0).val (readings mem))
variable (writePlace : TaskReadback.Placement pub Y report rows tasks supp count a.header.packetBase a.cellBank a.stop deckEnd)
variable (gap : deckEnd ≤ reserved.start)
variable (source : ∀ out : Memory w, readings out=H.image (pub 0).val (readings mem) →
  TaskReadback.Setup pub out report rows tasks supp count controls)
variable (fieldCount : report.scalars=Fintype.card F)

section
variable (codec : Cells.Codec)
local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "Values" => TaskReadback.Matrices F (Reports.Layout.digits report) rows

include ready original openPlace writePlace gap source fieldCount in
/-- Full finite-field multiplier after the owned row program, on its real
passing memory, with the two true charges subtracted from the overall clock. -/
theorem passing_factors_for (ticks burst clock : ℕ)
    (padding : (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem))
    (time : H.cost (pub 0).val (readings mem) ≤ ticks)
    (wide : 2*Fintype.card F<w) (privateRoom : 2*Fintype.card F<fuel)
    (oneWord : 1 ≤ TeamScales.width N (1/2)) (wordCap : TeamScales.width N (1/2) ≤ burst)
    (choiceCap : N^25 ≤ clock) :
    ∃ z : Evaluator.Returns OpenSuffix.code pub mac bank mem,
      ∃ E : Values ≃ Evaluator.Returns prepareTasks pub mac z.val.2.1 z.val.2.2,
      readings z.val.2.2=H.image (pub 0).val (readings mem) ∧
      (∀ c : Values, ∀ i : Fin rows.length,
        ((Reports.rebit rows ((E c).val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits=
          FiniteScalarRounds.stream F (c i)) ∧
      ∀ X : Values → Cells.Inputs F, (∀ c : Values, let out := E c
        Cells.Prepared (X c) pub out.val.2.2 N codec ∧ CubePacket.Sources Y (X c).layout ∧
        traceCost z.val.1+traceCost out.val.1+(X c).validatorCost pub out.val.2.2+(X c).scalarCost+Y.cost ≤ ticks) →
      boundedWeight pub lib ret fuel code bank mem ticks burst clock =
        (∑ c : Values, (X c).hostFactor pub (E c).val.2.2) * ∏ i, Y.scalar i := by
  obtain ⟨z,image,_,suffix⟩ := passing_for (F:=F) pub N bank mem codec H ready ticks burst clock padding time
  have held := original.transfer Y (OpenSuffix.placed_words H a reserved deckEnd Y ready openPlace z.property
    writePlace.ordered.1 writePlace.ordered.2.2.2 gap writePlace.operands)
  obtain ⟨E,bits,factors⟩ := TaskReadback.report_factors_for pub z.val.2.1 z.val.2.2 N Y report rows tasks supp count controls
    (source _ image) writePlace held fieldCount codec (ticks-traceCost z.val.1) burst clock wide privateRoom oneWord wordCap choiceCap
  refine ⟨z,E,image,bits,fun X checked => suffix.trans (factors X ?_)⟩
  intro c
  obtain ⟨cell,locations,clockRoom⟩ := checked c
  exact ⟨cell,locations,by omega⟩

end

local notation "lib" => Cells.library F
local notation "ret" => Cells.terminals F
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "Values" => TaskReadback.Matrices F (Reports.Layout.digits report) rows

include ready original openPlace writePlace gap source fieldCount in
/-- Full finite-field multiplier after the owned row program, on its real
passing memory, with the two true charges subtracted from the overall clock. -/
theorem passing_factors (ticks burst clock : ℕ)
    (padding : (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem))
    (time : H.cost (pub 0).val (readings mem) ≤ ticks)
    (wide : 2*Fintype.card F<w) (privateRoom : 2*Fintype.card F<fuel)
    (oneWord : 1 ≤ TeamScales.width N (1/2)) (wordCap : TeamScales.width N (1/2) ≤ burst)
    (choiceCap : N^25 ≤ clock) :
    ∃ z : Evaluator.Returns OpenSuffix.code pub mac bank mem,
      ∃ E : Values ≃ Evaluator.Returns prepareTasks pub mac z.val.2.1 z.val.2.2,
      readings z.val.2.2=H.image (pub 0).val (readings mem) ∧
      (∀ c : Values, ∀ i : Fin rows.length,
        ((Reports.rebit rows ((E c).val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits=
          FiniteScalarRounds.stream F (c i)) ∧
      ∀ X : Values → Cells.Inputs F, (∀ c : Values, let out := E c
        Cells.Prepared (X c) pub out.val.2.2 N ∧ CubePacket.Sources Y (X c).layout ∧
        traceCost z.val.1+traceCost out.val.1+(X c).validatorCost pub out.val.2.2+(X c).scalarCost+Y.cost ≤ ticks) →
      boundedWeight pub lib ret fuel code bank mem ticks burst clock =
        (∑ c : Values, (X c).hostFactor pub (E c).val.2.2) * ∏ i, Y.scalar i :=
  passing_factors_for pub N bank mem H ready a reserved deckEnd Y original report rows tasks supp count controls
    openPlace writePlace gap source fieldCount .dense ticks burst clock padding time wide privateRoom oneWord wordCap choiceCap

end FiniteEvaluator.OwnedContinuation

end BorderVNP
end Computability
end OAI

end
