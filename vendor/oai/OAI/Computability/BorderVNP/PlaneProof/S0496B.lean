module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0468B
public import OAI.Computability.BorderVNP.PlaneProof.S0492
public import OAI.Computability.BorderVNP.PlaneProof.S0367
public import OAI.Computability.BorderVNP.PlaneProof.S0401B
public import OAI.Computability.BorderVNP.PlaneProof.S0475B
public import OAI.Computability.BorderVNP.PlaneProof.S0491B
public import OAI.Computability.BorderVNP.PlaneProof.S0440
public import OAI.Computability.BorderVNP.PlaneProof.S0453B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNativeProjection

/-! # Projection of every frozen-tape history onto its original geometric history

The statement ranges over all profile digits, including invalid count words.
It identifies the accepted word with the very same code of the original
dependent history and projects every returned geometric bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape ProgramSchemas EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap w)
    (base : Format) (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start)) (wr : WidthRanges S start T w) (hm : 0 < m)

/-- Every augmented outer step evaluates to its original state and flag on
the public geometry pins, on every possible child and histogram assignment. -/
theorem tapeSteps_project :
    StepsProject (fun _ z => .inl (.inl z)) (R.tapeSteps base header leaf wr hm) R.machine.steps := by
  intro t ht xg result
  exact R.tapeStep_project base t ht (prepHeader (S:=S) t header) (wr.initial t ht)
    (R.stageSteps base header leaf wr hm t ht) (R.stageSteps_project base header leaf wr hm t ht) xg result


variable {σ : Type} [Fintype σ] (init : Frame σ (outerPins S start w base 0))
    (source : Frame σ (Boundary.Pins S start (boundaryShape S start) w 0))
    (x : σ → Bool) (same : init.eval x ∘ (fun z => .inl (.inl z)) = source.eval x)
include same

/-- For the complete real compiled tree the projection covers both returned
geometry and the bank flag, even for guesses failing at an internal node. -/
theorem tapeCompile_project (g : Slot (fan S) (Machine.Guess S start (fun _ _ => w)) T → Bool) :
    output (R.tapeSteps base header leaf wr hm) T le_rfl (repeatLeaf (fan S) init T) x g ∘ (fun z => .inl (.inl z)) = output R.machine.steps T le_rfl (repeatLeaf (fan S) source T) x g ∧
      flag (R.tapeSteps base header leaf wr hm) T le_rfl (repeatLeaf (fan S) init T) x g = flag R.machine.steps T le_rfl (repeatLeaf (fan S) source T) x g :=
  (R.tapeSteps_project base header leaf wr hm).repeatLeaf T le_rfl init source x x same g

variable (bottom : Admissible (Boundary.Good (S:=S) (start:=start) (bits:=bits)
    (shape:=boundaryShape S start) (w:=w) budget) 0) (seedRead : source.eval x = bottom.val.words)
variable {reserve : ℕ} (widths : ℕ → ℕ) (order : ∀ j, Machine.Guess S start (fun _ _ => w) j ≃ Fin (widths j)) (fit : broadcastWidth (fan S) widths T ≤ reserve)

/-- Every padded word accepted by the augmented machine is the unique original
dependent history code. All unused positions obey the original zero-padding rule. -/
theorem tapeCode_valid (profile : Fin reserve → Bool) :
    validProfile (broadcastOrder (fan S) widths order T) fit (fun g => flag (R.tapeSteps base header leaf wr hm) T le_rfl (repeatLeaf (fan S) init T) x g = true) profile ↔
      ∃! q : (packHistory bottom R.machine.epoch T).Index, (R.machine.nativeCode bottom source x seedRead widths order fit q).val = profile := by
  have eqn : (fun g => flag (R.tapeSteps base header leaf wr hm) T le_rfl (repeatLeaf (fan S) init T) x g = true) = (fun g => flag R.machine.steps T le_rfl (repeatLeaf (fan S) source T) x g = true) := by
    funext g
    rw [(R.tapeCompile_project base header leaf wr hm init source x same g).2]
  exact (congrArg (fun test => validProfile (broadcastOrder (fan S) widths order T) fit test profile) eqn).to_iff.trans
    (R.machine.nativeCode_valid bottom source x seedRead widths order fit profile)

/-- Decoding the original code in the augmented machine returns the exact
same state of that history, with its stored routes, directory and padding. -/
theorem tapeCode_geometry (q : (packHistory bottom R.machine.epoch T).Index) :
    output (R.tapeSteps base header leaf wr hm) T le_rfl (repeatLeaf (fan S) init T) x (readProfile (broadcastOrder (fan S) widths order T) fit (R.machine.nativeCode bottom source x seedRead widths order fit q).val) ∘ (fun z => .inl (.inl z)) =
      ((packHistory bottom R.machine.epoch T).term q).val.words :=
  (R.tapeCompile_project base header leaf wr hm init source x same _).1.trans
    (R.machine.nativeCode_state bottom source x seedRead widths order fit q)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTimedSiteColumns

/-! # All live reader columns on the single sewn startup and its real clock -/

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
variable {R r mult tally w pins e m g : ℕ} {Q Γ : Type} [Fintype Q] {α ξ : ℝ}
variable (reader : ChosenReader chart (R+1) r mult tally w pins)
variable (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
local notation "P" => Code.program (withStartup eval)
local notation "physical" => TimedProcessor.machine P lib mark
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pins
local notation "l" => link ξ (R+1) (k+1)
local notation "a" => freeWidth physical α 32 64 r w (k+1)
local notation "off" => adviceOffsetWith physical r 32 64 w (k+1)
variable (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark) ((withStartup eval).slots+1) 64 32 α ξ r (k+1) R w e)
variable (L : Routing.WireLayout (R+1) r (link ξ (R+1) (k+1)))
local notation "arena" => reader.startupArenaWith (n:=(k+1)) (reg:=64) physical a l L.header
variable (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word w)
local notation "place" => fun u : Fin (R+1) => ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "pack" => fun u : Fin (R+1) => reader.packetAt (place u)
variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)


open CellEntries ResiduePins ResidueIndex ResidueBox

local notation "pdim" => pairedTableParameters (k+1) s
local notation3 (prettyPrint := false) "live" j => (boxPinCodec pdim reader.rankFits reader.boxFits).encode j
local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros lib ((k+1)^25+1)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
/-- Split every reader column into its unit and positive branches on the very
same installed field packet. The real boot fits its native cutoffs, and every
exterior rejected by a team header check has zero joint positive contribution.
The remaining-index expression uses exactly the sewn parse tape. -/
theorem ChosenReader.jointSiteColumns (modes : AllocatedPacketModes eval lib mark geo L.header reader.packetBitCount pack)
    (ready : AllocatedPacketReady eval lib mark geo L.header reader.packetBitCount pack)
    (rejects : AllocatedPacketRejects eval lib mark geo L.header reader.packetBitCount pack)
    (extra : Fin (R+1) → Arg → Word w) (regs : Fin (R+1) → Bank w)
    (advice : Fin (R+1) → Fin r → Bool) (free : Fin (R+1) → Fin r → Fin a → Bool) :
    let S := TimedProcessor.scaleData P lib mark geo extra regs advice free
    let T := reader.startupSitesWith physical P S place geo.fits D boot geom bootBits geomBits strings L.header
    let G := SewnTape.wiring (k:=k) (regs:=64) (w:=w) (ec:=e) (width:=w+1) physical geo.fits
      (T.enrichedFree physical P (k+1) e l) indexWidth
    let args := fun u => (arena).unitAddresses off (pack u)
    (∀ u, let ad := args u
      ad.Fitted G u (pack u) (T.publicWords u) off ∧
      packetUnitBudget ad.advice.count w (G.transferFrame u ad.header ad.dst)
        (G.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ T.limit.val) ∧
    ∀ j : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin pdim) (chart.pinRadius (R+1) r),
      signedContraction G.slot (live j) = (if (live j)=(live reader.star) then 1 else 0)+
        ∑ ext, ∏ u, positiveMaskedNativeValue G eval mac T.publicWords T.registers args (live j)
          T.limit.val T.burst.val ((k+1)^25) ext u ∧
      ∀ ext, ¬ PositiveExterior G args (live j) w ext →
        (∏ u, positiveMaskedNativeValue G eval mac T.publicWords T.registers args (live j)
          T.limit.val T.burst.val ((k+1)^25) ext u)=0 := by
  intro S T G args
  have ok := reader.sewn_startup_checks eval lib mark geo L valuation entry totals extension D boot geom bootBits
    geomBits strings ready rejects extra regs advice free
  refine ⟨ok.1,fun j => ⟨?_,ok.2 (live j)⟩⟩
  exact reader.sewn_startup_modes eval lib mark geo L valuation entry totals extension D boot geom bootBits geomBits
    strings modes extra regs advice free (live j)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeArgumentRoster

/-! # Dispatch owner readback on the complete native signed argument stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch TypedTaskBuilder CellPacket.Supplement.Batch

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}

/-- All genuine returns from the three argument writers have the published packed
pointers and words at the exact memory produced by their consecutive execution. -/
theorem SparseCallInput.return_memory (src : SparseCallInput pub m)
    (r : Returns (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac s m) :
    r.val.2.2=TypedBatch.written src.compressed src.tasks src.count := by
  obtain ⟨es,t,first,_,_,_⟩ := entry_run (pub:=pub) (mac:=mac) s m src.merge src.frame src.pointer src.length src.base
    src.indirect src.taskRoom src.controlRoom src.source src.apart
  let patched := written m src.merge src.count
  obtain ⟨bs,u,mu,second,_,effect,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) t patched src.layout src.owned
    src.root src.loaded (src.root ▸ src.frame) src.header src.initial src.independent
  have same : mu=src.compressed := funext fun a => Fin.ext (congrFun (effect.trans src.image.symm) a)
  subst mu
  obtain ⟨xs,v,last,_,_⟩ := TypedBatch.entry_run pub mac u src.compressed src.tasks src.typed.frame src.typed.width
    src.typed.base src.typed.length src.typed.space src.typed.allocated src.typed.stored src.typed.room
  exact (r.property.unique_of_deterministic (by decide) (first.seq (second.seq last))).2.2

/-- From the true sparse source and its actual encoded writes, the final native
typed return reads the same complete roster as the preceding patched memory. -/
theorem SparseCallInput.return_roster (src : SparseCallInput pub m) (f : Frame) (owner : ℕ → ℕ)
    (old : OwnerTable pub (written m src.merge src.count) f owner)
    (registers : ∀ i < src.layout.count, ∀ k ∈ [0,14,15], (src.owned i).Outside src.layout i (src.layout.frame+k))
    (owners : ∀ i < src.layout.count, ∀ j < f.count, (src.owned i).Outside src.layout i (f.address j))
    (r : Returns (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac s m) :
    OwnerTable pub r.val.2.2 f owner := by
  let patched := written m src.merge src.count
  have keep (a : ℕ) (clear : ∀ i < src.layout.count, (src.owned i).Outside src.layout i a) :
      src.compressed a=patched a := by
    apply Fin.ext
    change readings src.compressed a = readings patched a
    rw [src.image]
    exact SparseExterior.written_preserve src.layout src.owned (readings patched) (i:=0) (Nat.zero_le _) a
      fun i _ hi => clear i hi
  have compact : OwnerTable pub src.compressed f owner := old.kept
    (fun k hk => keep _ (src.root ▸ fun i hi => registers i hi k hk))
    (fun j hj => keep _ fun i hi => owners i hi j hj)
  rw [src.return_memory r]
  obtain ⟨frame,column⟩ := src.typed.control.survives
  rw [compact.frame] at column
  refine ⟨frame.trans compact.frame,fun i hi => ?_⟩
  change (TypedBatch.written src.compressed src.tasks src.count (f.address i)).val=_
  rw [column i hi]; exact compact.atRow i hi

/-- On an actual return of the six signed argument stages, the full native row
count, order and ownership are precisely the ones read by the real typed-task
builder. The allocator's three disjoint windows prove preservation of both the
owner and frame columns through the subsequent sparse writes. -/
theorem ownerTable_on_arguments {Site : Type} (r : Returns SignedPrep.arguments pub mac s m)
    (rows : CellControlRows.Layout) (arena : SignedTaskArena.Layout) (ctl : ℕ)
    (p : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) :
    let parts := (argumentVisitsEquiv pub mac s m).symm r
    let old := readings parts.1.val.2.2
    ∀ src : SparseCallInput pub parts.2.1.val.2.2,
    (pub 0).val=rows.frame → rows.toLayout.Fields old → rows.toLayout.Room old w →
    (∀ c < rows.cells, old (rows.sorted+rows.padded+(rows.stops+c))-old (rows.sorted+rows.padded+c)-1 =
      3*((p c).parts.length+3)) →
    rows.frame+16 ≤ rows.sorted → rows.frame+16 ≤ rows.merged →
    rows.sorted+rows.padded ≤ rows.calls → rows.merged+rows.cells ≤ rows.calls →
    src.merge=(fun i => (produced rows old p geom extra i).cell) → src.count=rows.before old rows.cells →
    src.layout=SparseExterior.batchLayout arena rows.frame ctl src.count →
    (∀ i < src.count, (src.owned i).global < arena.fragments.cells) →
    (∀ i < src.count, (src.owned i).field.bytes.length ≤ arena.fragments.stride) →
    rows.frame+112 ≤ arena.fragments.external → rows.calls=arena.before.limit → rows.cells ≤ arena.cube.cells →
    OwnerTable pub r.val.2.2 ⟨rows.team,rows.calls,rows.cells⟩ (rows.owner old) := by
  intro parts old src fp fields room span low low' high high' merge count layout global width early calls cells
  obtain ⟨es,t,mt,builder,_,image⟩ := TypedTaskBuilder.program_run pub mac parts.1.val.2.1 parts.1.val.2.2 rows.toLayout
    fp fields room
  have actual : readings parts.2.1.val.2.2=rows.toLayout.published old := by
    rw [(parts.2.1.property.unique_of_deterministic (by decide) builder).2.2]
    exact image
  let f := Frame.mk rows.team rows.calls rows.cells
  have patched : OwnerTable pub (written parts.2.1.val.2.2 src.merge src.count) f (rows.owner old) := by
    rw [merge,count]
    exact ownerTable_supplemented rows old p geom extra fp fields room actual span ⟨low,low'⟩ ⟨high,high'⟩
  have guards := SparseExterior.frame_owners_outside arena rows.frame ctl src.count src.owned f global width early calls cells
  have result := src.return_roster f (rows.owner old) patched (by
    rw [layout]
    intro i hi k hk
    have small : k < 112 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; omega
    exact guards.1 i hi k small) (by rw [layout]; exact guards.2) parts.2.2
  have endState := congrArg (fun r : Returns SignedPrep.arguments pub mac s m => r.val.2.2)
    ((argumentVisitsEquiv pub mac s m).apply_symm_apply r)
  change parts.2.2.val.2.2=r.val.2.2 at endState
  rw [←endState]; exact result

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterReturnedOwnedDeck

/-! # Genuine field-deck contents and allocated lookup pointers at the owned entry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0347 (detOfUnsigned)

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {T : TeamRows.Returns (Fin (R+1)) ar w}
variable {template : Frame} {count : ℕ} {F : Type*} [Fintype F]
variable (table : TableEntry ar.n ar.b ar.h ar.K ar.s → F)

/-- The actual natural-word installer in the route-to-owned handoff determines the fixed
lookup words, independently of the number of packet vertices on this team. -/
theorem OwnedHandoff.installed_words {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    (handoff : OwnedHandoff f g src ar decl group template id count T)
    (u : Fin (R+1)) (lookupFrame : Frame) :
    CubeDeck.WordsAt lookupFrame ar.stop id (readings (T.input u)) := by
  let layout := CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
  let base := CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s
  let hist := H u
  obtain ⟨_,installed⟩ := handoff.install u
  have test := CubeConstants.install_run hist.pub hist.macros hist.history.val.2.1 hist.history.val.2.2
    layout base id (handoff.fits u) (handoff.fields u)
  have det := detOfUnsigned _ (CubeConstants.install_unsigned id).1
  have image := ((test.asTest det).sound installed).2
  have values := CubeConstants.image_values layout id (readings hist.history.val.2.2) (handoff.fits u) rfl rfl
  have deck : CubeDeck.WordsAt template ar.stop id (readings (T.input u)) := by
    change readings (T.input u) = CubeConstants.image layout base id (readings hist.history.val.2.2) at image
    rw [image]; exact ⟨values.1,values.2.1,values.2.2.1,values.2.2.2⟩
  exact CubeDeck.WordsAt.preserve template ar.stop id deck lookupFrame (fun _ _ _ => rfl)

/-- Read back the finite field framing from its actual native initializer. -/
theorem OwnedHandoff.installed_deck
    (handoff : OwnedHandoff f g src ar decl group template (CubeDeck.entry table) count T)
    (u : Fin (R+1)) (lookupFrame : Frame) :
    CubeDeck.At table lookupFrame ar.stop (readings (T.input u)) := handoff.installed_words u lookupFrame

omit [Fintype F] in
/-- Transfer a physical primary frame word through the shared writer, real transmission,
and native constant installation. The emitter publishes its count at slot thirteen. -/
theorem SharedWriters.owned_input_word (writer : SharedWriters f g src) {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    (handoff : OwnedHandoff f g src ar decl group template id count T) (u : Fin (R+1))
    (j : ℕ) (bounded : j < 112) (separate : j ≠ 13) :
    readings (T.input u) (readings (T.pub u) 0+j) = src u (readings (T.pub u) 0+j) := by
  rw [handoff.pub]
  let frame := readings (H u).pub 0
  have before : frame+j < ar.header.header := (Nat.add_lt_add_left bounded frame).trans_le (handoff.room u).primary
  obtain ⟨_,install⟩ := handoff.install u
  let l := ar.scanner frame u.val decl.1.val ar.rowSelectorBits
  have cell : frame+j ∈ TeamRowSources.source l ar.powerBase ar.n :=
    TeamRowSources.primary (l := l) bounded
  have installed := TeamHistory.install_scanner_source (H u) ar u.val decl.1.val ar.rowSelectorBits template id
    (handoff.room u).primary (handoff.room u).axes (handoff.fits u) (handoff.fields u) install _ cell
  have old := writer.returned_static ar frame count (handoff.table u) u (frame+j)
    (before.trans_le (Evaluator.secondary_le_records ar)) (by rw [handoff.frame]; exact Nat.add_left_cancel.mt separate)
  exact (congrArg Fin.val installed).trans old

/-- Five scalar lookups determined by the allocation of the task and operand arrays.
The pointer to the actual owned triples and the four installed deck pointers are
provided separately by the returned route and the native constant initializer. -/
structure LookupPointers (frame : Frame) (dst base : ℕ) (m : ℕ → ℕ) : Prop where
  descriptors : m (base+45) = frame.descriptors
  destination : m (base+71) = dst
  references : m (base+80) = frame.refs
  width : m (base+83) = frame.width
  vertices : m (base+84) = frame.vertices

/-- The actual constant installer and real sender metadata provide all boot conditions
for reading the recovered field cube in the owned scanner's memory. -/
theorem SharedWriters.owned_word_boot {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} (writer : SharedWriters f g src)
    (handoff : OwnedHandoff f g src ar decl group template id count T)
    (u : Fin (R+1)) (frame : Frame) (dst : ℕ)
    (triples : frame.triples = ar.vertexBase) (recipe : frame.recipes = ar.stop+2)
    (zero : frame.zeroAddr = ar.stop) (one : frame.oneAddr = ar.stop+1) :
    let pub := T.pub u
    let mem := T.input u
    LookupPointers frame dst (readings pub 0) (src u) →
      CubeDeck.WordsAt frame ar.stop id (readings mem) ∧
      Frame.resident {frame with count := readings mem (readings pub 0+46)} (readings pub) (readings mem) ∧
      readings mem (readings pub 0+47) = CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s ∧
      readings mem (readings pub 0+71) = dst := by
  intro pub mem ptr
  have got (j : ℕ) (bound : j < 112) (other : j ≠ 13) := writer.owned_input_word handoff u j bound other
  let hist := H u
  let fr := readings hist.pub 0
  obtain ⟨_,install⟩ := handoff.install u
  have prev (j : ℕ) (bound : j < 112) : readings mem (readings pub 0+j) = readings hist.history.val.2.2 (fr+j) := by
    have cell : fr+j ∈ TeamRowSources.source (ar.scanner fr u.val decl.1.val ar.rowSelectorBits) ar.powerBase ar.n :=
      TeamRowSources.primary (l := ar.scanner fr u.val decl.1.val ar.rowSelectorBits) bound
    have preserved := TeamHistory.install_scanner_source hist ar u.val decl.1.val ar.rowSelectorBits template id
      (handoff.room u).primary (handoff.room u).axes (handoff.fits u) (handoff.fields u) install _ cell
    dsimp only [pub]; rw [handoff.pub]; exact congrArg Fin.val preserved
  obtain ⟨z,o,rec,ids⟩ := handoff.fields u
  have vertex : src u (readings pub 0+78) = ar.vertexBase := by
    dsimp only [pub]; rw [handoff.pub]; exact (handoff.source u).triples
  exact ⟨handoff.installed_words u frame,⟨rfl,(got 78 (by decide) (by decide)).trans (vertex.trans triples.symm),
    (prev 79 (by decide)).trans (rec.trans recipe.symm),(got 80 (by decide) (by decide)).trans ptr.references,
    (got 45 (by decide) (by decide)).trans ptr.descriptors,(prev 81 (by decide)).trans (z.trans zero.symm),
    (prev 82 (by decide)).trans (o.trans one.symm),(got 83 (by decide) (by decide)).trans ptr.width,
    (got 84 (by decide) (by decide)).trans ptr.vertices⟩,(prev 47 (by decide)).trans ids,
    (got 71 (by decide) (by decide)).trans ptr.destination⟩

/-- Physical lookup pointers and deck for the field-framed specialization. -/
theorem SharedWriters.owned_lookup_boot (writer : SharedWriters f g src)
    (handoff : OwnedHandoff f g src ar decl group template (CubeDeck.entry table) count T)
    (u : Fin (R+1)) (frame : Frame) (dst : ℕ)
    (triples : frame.triples = ar.vertexBase) (recipe : frame.recipes = ar.stop+2)
    (zero : frame.zeroAddr = ar.stop) (one : frame.oneAddr = ar.stop+1) :
    let pub := T.pub u
    let mem := T.input u
    LookupPointers frame dst (readings pub 0) (src u) →
      CubeDeck.At table frame ar.stop (readings mem) ∧
      Frame.resident {frame with count := readings mem (readings pub 0+46)} (readings pub) (readings mem) ∧
      readings mem (readings pub 0+47) = CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s ∧
      readings mem (readings pub 0+71) = dst :=
  writer.owned_word_boot handoff u frame dst triples recipe zero one

end TeamContraction

end BorderVNP
end Computability
end OAI

end
