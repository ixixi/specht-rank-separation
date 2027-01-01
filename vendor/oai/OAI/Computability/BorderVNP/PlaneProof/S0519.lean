module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0514
public import OAI.Computability.BorderVNP.PlaneProof.S0448B
public import OAI.Computability.BorderVNP.PlaneProof.S0497B
public import OAI.Computability.BorderVNP.PlaneProof.S0509
public import OAI.Computability.BorderVNP.PlaneProof.S0481B
public import OAI.Computability.BorderVNP.PlaneProof.S0377
public import OAI.Computability.BorderVNP.PlaneProof.S0512B
public import OAI.Computability.BorderVNP.PlaneProof.S0453
public import OAI.Computability.BorderVNP.PlaneProof.S0367
public import OAI.Computability.BorderVNP.PlaneProof.S0500B
public import OAI.Computability.BorderVNP.PlaneProof.S0512
public import OAI.Computability.BorderVNP.PlaneProof.S0503
public import OAI.Computability.BorderVNP.PlaneProof.S0483

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorOwnedReportSeed

/-! # The finite report seed on the actual opening image

The host writes inside the receiving-cell banks. The bundle writer and the
cell-control writer place their tables above the banks, and the latter stores
the owned count in frame word 90. This identifies the report setup words,
the receiving-team and bank columns, and the earlier canonical input widths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open Packing FiniteEvaluator BorderVNP.Cube VPVNP.BurstRAM

variable (t : Layout) {team frame offsets control live ports bundles b w : ℕ}
variable (owner : Fin bundles → Fin t.cube.cells) (header : Fin bundles → BottomReports.BundleHeader)
local notation "H" => t.openInputs team frame offsets control live ports bundles b owner header

/-- Physical layout of the finite report preparation on the signed arena. -/
noncomputable def Layout.allocatedReports (frame control : ℕ) : Reports.Layout :=
  Reports.allocatedLayout t.before frame control t.p.report.gadgets t.p.report.countWidth

variable {m : ℕ → ℕ}
variable (place : OpenSuffix.Placement (t.openInputs team frame offsets control live ports bundles b owner header)
  t.cube t.before frame m)
include place

/-- The host's true destinations and both compact bundle tables leave every
word below the cell banks intact at the input of the control writer. -/
theorem Layout.open_bundle_low (a : ℕ) (low : a<t.cube.cellBank) :
    (H).bundleImage frame m a=m a := by
  have dest := CubeAllocation.host_dest t.cube frame m place.pointer place.bank place.ends
  have clear := OpenSuffix.afterDeck_of_allocation (H) t.before t.open_table_order.2.2
    place.ranges place.bundles place.four place.six
  apply ((H).bundles.image_outside _ _ _ _ (.inl (low.trans_le clear.ranges))
    (.inl (low.trans_le clear.bundles))).trans
  exact HostScatter.Layout.prefix_outside _ _ _ _ (fun i hi side own => .inl (low.trans_le (dest i hi side own).1))

/-- The complete opening additionally writes the populated count in frame word
90. Every other address below the cell banks still has its original word. -/
theorem Layout.open_image_low (a : ℕ) (low : a<t.cube.cellBank) (count : a≠frame+90) :
    (H).image frame m a=m a := by
  have clear := OpenSuffix.afterDeck_of_allocation (H) t.before t.open_table_order.2.2
    place.ranges place.bundles place.four place.six
  have four := low.trans_le clear.four
  have six := low.trans_le clear.six
  have ne : a≠(H).control.frame+90 := count
  have outside : ¬(H).control.outputs a :=
    fun h => h.elim (fun v => four.not_ge v.1) (fun v => v.elim (fun z => six.not_ge z.1) ne)
  rw [OpenSuffix.Inputs.image,CellControlRows.Layout.published,Function.update_of_ne ne,
    CellControlRows.image_outside _ _ le_rfl outside]
  exact t.open_bundle_low owner header place a low

variable (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)
include room

/-- All seven setup words for the finite preparer come from the actual control
vector and the freshly published count of the preceding owned-cell scan. -/
theorem Layout.allocatedReport_seed (ready : OpenSuffix.Ready (H) frame m w)
    (controls : ∀ i : Fin 37, m (control+i.val)=t.controls i.val) (first : frame+112 ≤ control) :
    (t.allocatedReports frame control).Seed ((H).control.before ((H).bundleImage frame m) (H).control.cells)
      ((H).image frame m) := by
  have hctl := room.controlEnd.trans t.open_table_order.1
  have atControl (i : Fin 37) : (H).image frame m (control+i.val)=t.controls i.val :=
    (t.open_image_low owner header place _ (by have := i.isLt; omega) (by omega)).trans (controls i)
  have kept (a : ℕ) (low : a<t.cube.cellBank) (ne : a≠frame+90) :
      (H).image frame m a=(H).bundleImage frame m a :=
    (t.open_image_low owner header place a low ne).trans (t.open_bundle_low owner header place a low).symm
  have fw : (H).bundleImage frame m (frame+92)=control := ready.fields.frame.2.2.2.2.2.2.2
  refine ⟨(kept (frame+92) (by omega) (by omega)).trans fw,?_,atControl 17,atControl 27,atControl 22,atControl 14,atControl 7⟩
  exact Function.update_self _ _ _

/-- The signed arena's finite seed at the exact output of any native execution
of all four opening stages. -/
theorem Layout.report_seed_after_return {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s z : Bank w} {input output : Memory w} {events : List (TeamRAM.Event w)}
    (base : (pub 0).val=frame) (initial : readings input=m)
    (ready : OpenSuffix.Ready (H) frame m w)
    (controls : ∀ i : Fin 37, m (control+i.val)=t.controls i.val) (first : frame+112 ≤ control)
    (run : Runs pub mac OpenSuffix.code s input events z output) :
    (t.allocatedReports frame control).Seed ((H).control.before ((H).bundleImage frame m) (H).control.cells)
      (readings output) := by
  have native : OpenSuffix.Ready (H) (pub 0).val (readings input) w := by rwa [base,initial]
  have image : readings output=(H).image (pub 0).val (readings input) := ((OpenSuffix.run (H) native).sound run).2
  rw [image,base,initial]
  exact t.allocatedReport_seed owner header place room ready controls first

/-- A genuine native directory entry supplies the owner and bank address of each
physical cell. The canonical width comes from the earlier routing geometry,
preserved through both native writers and the first three opening stages. -/
theorem Layout.open_report_sources {input original written : ℕ → ℕ} {R : ℕ}
    (axis : Fin (t.cube.n+1))
    (entry : Evaluator.NativeEntry t.cube frame control axis R input original written)
    (keep : CubeAllocation.HostRetention t.cube frame original written m)
    (widthEnd : offsets+2*t.cube.cables+t.cube.cells ≤ t.cube.header.header)
    (c : ℕ) (hc : c<t.cube.cells) :
    (H).bundleImage frame m (t.cube.hostDirectory+2*c)=(t.cube.receivingOwner frame axis R input c).val ∧
    (H).bundleImage frame m (t.cube.hostDirectory+2*c+1)=t.cube.cellBank+c*t.cube.cellStride ∧
    (H).bundleImage frame m (offsets+2*t.cube.cables+c)=original (offsets+2*t.cube.cables+c) := by
  have high := t.open_table_order.2.1
  have lower := room.offsetsLow
  have upper := room.offsetsEnd
  obtain ⟨_,labels,weights,owners,pair,host,_,_⟩ := t.cube.writer_order
  obtain ⟨_,_,dir⟩ := entry.image
  have own := (dir.hostRows c hc).1
  rw [Nat.mul_comm c 2] at own
  refine ⟨(t.open_bundle_low owner header place _ (by omega)).trans ((keep.tables _ (by omega) (by omega)).trans own),
    (t.open_bundle_low owner header place _ (by omega)).trans (place.bank c hc),?_⟩
  exact (t.open_bundle_low owner header place _ (by omega)).trans (keep.geometry lower _ (by omega) (by omega))

omit place room

/-- The physical routing allocator places the whole canonical-width column
before the signed control vector. This supplies the header bound for every
owned cell's canonical-width readback. -/
theorem Layout.OpenRoom.routing_width_end {t : Layout} {frame origin control live ports bundles width w : ℕ}
    (room : t.OpenRoom frame (RoutingOutputs.bases origin t.cube.cables t.cube.cells bundles).ends control
      live ports bundles width w)
    (address : control=RoutingOutputs.controlsBase origin t.cube.cables t.cube.cells bundles ports) :
    (RoutingOutputs.bases origin t.cube.cables t.cube.cells bundles).ends+2*t.cube.cables+t.cube.cells ≤
      t.cube.header.header := by
  have hi := room.controlEnd
  rw [address] at hi
  dsimp only [RoutingOutputs.bases,RoutingOutputs.controlsBase] at hi ⊢
  omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPublishedOwnerWidth

/-! # Read the physical owner's private-wire width before choosing its bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM CellMacro.Generator BorderVNP.Cube TeamContraction CompactMachine CellDispatch
open CellPacket CellPacketGeometry.History.Native.Terminal CellPacketGeometry CellSparse
open Crossing Packing Packing.Inherited Packing.CellAddresses
open scoped Classical

variable {T n w axes box lanes sel symbols C : ℕ} {id : TableEntry axes box lanes sel symbols → ℕ}
    (S : Fin T → PositiveTeam id SparseExterior.driver n w) (p : ∀ u, (S u).Prefix)
    (owner : Fin C → Fin T) (base : Fin T → ℕ)
    (table : ∀ u, OwnerTable (S u).pub ((S u).postMemory (p u)) ⟨u.val,base u,C⟩ (ownerWord owner))

include table in
/-- The physical native three-word table at the sole owner of a numbered
cell contains that owner's tag and covers the cell ordinal. -/
theorem dispatchOwner (c : Fin C) :
    let u := owner c
    let f := Frame.ofMemory (S u).pub ((S u).postMemory (p u))
    c.val<f.count ∧ readings ((S u).postMemory (p u)) (f.address c.val)=f.team := by
  intro u f
  rw [show f = ⟨u.val,base u,C⟩ from (table u).frame]
  refine ⟨c.isLt,?_⟩
  exact ((table u).atRow c.val c.isLt).trans (by simp [ownerWord,u])

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (state : Site.Programs N)

private theorem place_private {Key Slot : Type} (field : SiteWords.Directory Key Slot (C+1))
    (places : Fin (C+1) → Placed Slot) (shape : TypedBatch.SourceShape places field) (c : Fin C) :
    (placeAt places c.val).privateWires=field.privateWires c.castSucc := by
  have number : (⟨min c.val C,Nat.lt_succ_of_le (min_le_right ..)⟩ : Fin (C+1))=c.castSucc :=
    Fin.ext (Nat.min_eq_left c.isLt.le)
  exact (congrArg (fun i => (places i).privateWires) number).trans (shape.privateWires c.castSucc)

include table in
/-- At every owned ordinal of every attained tuple, the published private
word is exactly the number of private bank digits of its decoded network.
The geometry emitter supplies its physical row header. The supplement, report
digits and restored exterior can vary arbitrarily at that row. -/
theorem published_owner_width {Key Slot : Type}
    (directory : Fin T → SiteWords.Directory Key Slot (C+1))
    (places : Fin T → Fin (C+1) → Placed Slot)
    (shape : ∀ u, TypedBatch.SourceShape (places u) (directory u))
    (emitted : ∀ (u : Fin T) (c : Fin C), (directory u).privateWires c.castSucc =
      FinalCell.privateBits N (fun v => (cell v).val) (fun v => (state v).program) c.val)
    (published : ∀ u, let f := Frame.ofMemory (S u).pub ((S u).postMemory (p u))
      ∀ i < f.count, readings ((S u).postMemory (p u)) (f.address i)=f.team →
        (((S u).generated (p u)).cell i).privateWires=(placeAt (places u) i).privateWires)
    (c : Fin C) : (((S (owner c)).generated (p (owner c))).cell c.val).privateWires =
      externalBase N cell c (fun v => (state v).program.size) := by
  obtain ⟨inside,owns⟩ := dispatchOwner S p owner base table c
  have real := published (owner c) c.val inside owns
  obtain ⟨guesses,localSize,_⟩ := FinalReports.bank_sizes N cell (fun v => (state v).program) c
  refine real.trans ((place_private (directory (owner c)) (places (owner c)) (shape (owner c)) c).trans
    ((emitted (owner c) c).trans ?_))
  exact congrArg₂ Nat.add guesses localSize

section Returning
variable {R : ℕ} (S₁ : Fin (R+1) → PositiveTeam id SparseExterior.driver n w) (p₁ : ∀ u, (S₁ u).Prefix)
    (owner₁ : Fin C → Fin (R+1)) (base₁ : Fin (R+1) → ℕ)
    (table₁ : ∀ u, OwnerTable (S₁ u).pub ((S₁ u).postMemory (p₁ u)) ⟨u.val,base₁ u,C⟩ (ownerWord owner₁))

include table₁ in
/-- Read the width on an attained native prefix directly from the two
physical receipts. The sparse task launcher returns its typed row image.
The supported continuation identifies its owner₁ call with that same
logical source, still before independent private bank bits are chosen. -/
theorem submitted_owner_width {Key Slot : Type}
    (directory : Fin (R+1) → SiteWords.Directory Key Slot (C+1))
    (places : Fin (R+1) → Fin (C+1) → Placed Slot)
    (shape : ∀ u, TypedBatch.SourceShape (places u) (directory u))
    (emitted : ∀ (u : Fin (R+1)) (c : Fin C), (directory u).privateWires c.castSucc =
      FinalCell.privateBits N (fun v => (cell v).val) (fun v => (state v).program) c.val)
    (records : Fin (R+1) → ℕ → List Record) (ext : Fin (R+1) → ℕ → SparseExterior.Field)
    (source : (u : Fin (R+1)) → PinStart.SparseSource id (fun v => (S₁ v).start) (u := u) (p₁ u))
    (submitted : ∀ u, (source u).arguments.rows.cells =
      fun i => SparseExterior.logicalCell (placeAt (places u) i) (records u i) (ext u i))
    (seen : ∀ u, let f := Frame.ofMemory (S₁ u).pub ((S₁ u).postMemory (p₁ u))
      ∀ i < f.count, readings ((S₁ u).postMemory (p₁ u)) (f.address i)=f.team →
        ((S₁ u).generated (p₁ u)).cell i=(source u).logicalAt i)
    (c : Fin C) : (((S₁ (owner₁ c)).generated (p₁ (owner₁ c))).cell c.val).privateWires =
      externalBase N cell c (fun v => (state v).program.size) := by
  apply published_owner_width S₁ p₁ owner₁ base₁ table₁ N cell state directory places shape emitted _ c
  intro u f i hi mine
  have hit := congrArg CellInput.privateWires (seen u i hi mine)
  have printed := congrArg CellInput.privateWires (congrFun (submitted u) i)
  exact hit.trans printed

end Returning

end RoutingISA.Evaluator.PositiveTeam

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenProfilePins

/-! # All saved terminal pins on the genuine selected profile of the frozen signed grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "V" => CoverScale.sites (Cube D) (d+1)
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "header" => WorkWords.grouped V extent
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "geom" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 "fmt" => Boundary.seedFormat G order position copies
local notation3 "source" => plan.frozenStart G order position σ

local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local notation3 "compiled" => plan.compiled
local notation3 (prettyPrint := false) "steps" => (compiled).tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "names" => (compiled).privateSiteRows key seeds


variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation3 (prettyPrint := false) "epochFormat" => ProgramSchemas.epoch S (d+1) w fmt T
local notation3 (prettyPrint := false) "aug" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local notation3 (prettyPrint := false) "base" => (plan.execute G order position σ).choose

/-- Geometry, the two true private extents (including every zero hole),
and the full chronological tape are on the three zero-gate selections of
one augmented output at the original native profile. -/
theorem frozen_profile_pins (room : 2*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor) < 2^(60*logWidth r n))
    (hook : Compiled.HookRoom S T (60*logWidth r n) (initialMass (D:=D) n r d copies headerFactor))
    (q : (packHistory seed₀ (compiled).machine.epoch T).Index) :
    let s := ((packHistory seed₀ (compiled).machine.epoch T).term q).val
    let p := (compiled).machine.terminalPrivatePrograms names number seed₀ old₀ q
    let raw := ((compiled).machine.nativeCode seed₀ base x rfl widths ord fit q).val
    let input := Retained.branch aug (broadcastOrder (fan S) widths ord T) fit x raw
    (Retained.Terminal.route epochFormat).eval input = s.words ∧
      (∀ b, Covers s.rows.flatten.site (fun v => if b then (p v).program.size else (p v).program.work)
        (Retained.Terminal.width epochFormat b) input) ∧
      (epochFormat).schema.Image ((Retained.Terminal.history epochFormat).eval input)
        (s.rows.flatten.site.trans Fin.valEmbedding) (fun v => (p v).program) := by
  intro s p raw input
  let y := output steps T le_rfl (repeatLeaf (fan S) source T) x ((compiled).machine.packBits seed₀ T le_rfl q)
  have original := plan.frozen_terminal_read G order position W tag sites edges ports table x wr hm seeds number room hook q
  have code := (compiled).machine.nativeCode_readProfile seed₀ base x rfl widths ord fit q
  have views := Retained.Terminal.read epochFormat aug (broadcastOrder (fan S) widths ord T) fit x raw
  have rawEq : readProfile (broadcastOrder (fan S) widths ord T) fit raw = (compiled).machine.packBits seed₀ T le_rfl q := code
  rw [rawEq] at views
  refine ⟨views.1.trans original.1,fun b => ?_,views.2.2.symm ▸ original.2.2⟩
  have sets := original.2.1 b
  have selected : (Retained.Terminal.width epochFormat b).eval input = (assignedColumn b).eval (y ∘ Sum.inl) := by
    refine (views.2.1 b).trans (funext fun z => ?_)
    exact (Frame.initial_eval (fun z => Sum.inr (z.1,b,z.2)) (y ∘ Sum.inl) z).symm
  exact ⟨fun i => by rw [selected]; exact sets.live i, fun i hi => by rw [selected]; exact sets.hole i hi⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPrefixFinishCalibration

/-! # The physical directories and word sizes used after the signed calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open GeometryAdvice Packing.RoutingOutputs CellPacketGeometry TerminalCells
open TeamContraction.ProcessorSlots RoutingISA RoutingISA.SignedTaskArena

/-- In the public geometry output the primary descriptor sort follows the
37 scalar controls. Both fit before the routed packet bank, including the
entire padded primary payload. -/
theorem signed_finish_directories (t : Layout) (A : StartupArena)
    (candidates reserve gates originals live p d depth field w chunks : ℕ) :
    let fresh := A.next+7*candidates
    let ordinary := signedGridOutputCount t.cube.cables t.cube.cells originals live 37 (Total p d)
    let outputs := ordinary+(2^depth+2^depth)
    let dest := Allocation.dest fresh reserve gates outputs field
    let ctl := controlsBase dest t.cube.cables t.cube.cells originals live
    let start := packetBase dest t.cube.cables t.cube.cells originals live 37
    let dirs := GeometryDirectories.published start p d (t.cube.cells+1) chunks ctl (Total p d) depth
    t.cube.header.header = Allocation.stop fresh reserve gates outputs field w →
      t.p.sorted = dirs.sorted → t.p.padded = dirs.padded → t.cube.cells ≤ t.p.report.cells →
      t.SparsePlacement A.frame ctl ∧ t.p.sorted+t.p.padded ≤ t.cube.header.packetBase ∧
        ctl+37 ≤ t.cube.header.packetBase := by
  intro fresh ordinary outputs dest ctl start dirs base sorted padded cells
  have frame : A.frame+112 ≤ fresh := by
    dsimp only [fresh,StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
    omega
  have left : fresh ≤ dest := by dsimp only [dest,Allocation.dest,Allocation.temp]; omega
  have lower : dest ≤ ctl := by dsimp only [ctl,controlsBase,bases]; omega
  have low : A.frame+112 ≤ ctl := frame.trans (left.trans lower)
  have row : start=ctl+37 := rfl
  have spread : t.p.sorted=start+(2^p+2^p) ∧ t.p.padded=2^d := ⟨sorted,padded⟩
  have region : start+((2^p+2^p)+(2^d+2^d))=dest+ordinary := by
    dsimp only [ordinary,start,signedGridOutputCount,packetBase,controlsBase,bases,count,Total]
    omega
  have high : dest+ordinary ≤ t.cube.header.header := by
    calc
      dest+ordinary ≤ dest+outputs := Nat.add_le_add_left (Nat.le_add_right ..) _
      _ ≤ t.cube.header.header := by
        rw [base]
        change dest+outputs ≤ dest+outputs+_+_
        omega
  have head : t.cube.header.header ≤ t.cube.header.packetBase := by
    unfold CubeHeaderInstall.Inputs.packetBase; omega
  have bank := t.open_table_order.1
  have split : ctl+37 ≤ t.p.sorted := by rw [spread.1,row]; exact Nat.le_add_right ..
  have full : t.p.sorted+t.p.padded ≤ t.cube.header.header := by
    apply le_trans _ (region.le.trans high)
    rw [spread.1,spread.2]; omega
  have below : ctl+37 ≤ t.cube.header.header := split.trans ((Nat.le_add_right ..).trans full)
  exact ⟨⟨low,(low.trans (Nat.le_add_right ..)).trans split,Or.inl split,below.trans bank,full.trans bank,cells⟩,
    full.trans head,below.trans head⟩

end PackedHistoryCircuit.Retained

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Padding.Banks DiagonalTallyAllocation
open FiniteEvaluator VPVNP.BurstRAM

/-- The physical parameters allocate a full machine word for every count and
exactly the scalar argument width for every cube table. The vertex count seen
by the lookup is bounded by the complete enumeration reserved in this arena. -/
theorem physical_finish_widths (arena : CubeArena.Layout) (dirs : GeometryDirectories)
    (n bundles marked params exponentWidth gadgets w fieldWidth bodyCap frame ctl : ℕ)
    (id : TableEntry arena.n arena.b arena.h arena.K arena.s → ℕ)
    (pub : Arg → Word w) (owner : Fin arena.header.d → ℕ) (team demand : ℕ)
    (data : Data arena.n arena.header.d arena.header.blocks arena.b arena.h arena.K arena.s) :
    let task : Layout := ⟨arena,id,physicalParameters arena dirs n bundles marked params exponentWidth gadgets w fieldWidth bodyCap⟩
    (reportLayout task.before task.after frame ctl params fieldWidth bodyCap arena.stop).countWidth = w ∧
      Tally.argumentWidth arena.n arena.b arena.h arena.K arena.s = task.p.report.cubeWidth ∧
      (gadgetLookup task pub owner team demand data).frame.count ≤ task.p.report.vertices :=
  ⟨rfl,rfl,CubeAllocation.team_count arena data.axis owner team⟩

/-- The high-water word bounds the team number and the report dimension,
including a team with an empty actual vertex enumeration. -/
theorem Layout.finish_word_room (t : Layout) {w u v k : ℕ} (fit : t.endAddress w u v k < 2^w) :
    0 < w ∧ t.dim < 2^w ∧ t.cube.teams < 2^w ∧ t.before.limit < 2^w := by
  have teams : t.cube.teams ≤ t.cube.hostDirectory+2*t.cube.cells := by
    unfold CubeArena.Layout.hostDirectory CubeArena.Layout.pairDirectory CubeArena.Layout.ownerBase; omega
  have before := (teams.trans t.open_table_order.2.1).trans t.open_table_order.2.2
  have extent : t.before.start ≤ t.before.limit := by rw [t.before.footprint]; omega
  have between : t.before.limit ≤ t.after.start := by
    change t.before.limit ≤ t.before.limit+3*t.cube.cells+7*t.cube.cells+
      t.p.scratchStride*t.cube.cells+t.p.burstStride*t.cube.cells
    omega
  have post : t.after.start ≤ t.after.fresh := by rw [t.after.footprint]; omega
  have localBase : t.after.fresh ≤ t.after.localBase := Nat.le_add_right ..
  have one : 1 < 2^w := by
    unfold endAddress entry DiagonalResidueRAM.gateBase at fit
    omega
  have pos : 0 < w := by cases w with | zero => simp at one | succ n => omega
  unfold endAddress entry valuation tallyBits DiagonalResidueRAM.gateBase at fit
  exact ⟨pos,by omega,by omega,by omega⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedFrozenTask

/-! # The scheduled and deployed signed evaluator have the same task layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots GeometryAdvice _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {paid : PaidIdentity F D m}
    {schedule : SiteSchedule paid} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {scales : EpochScales schedule (cube.pred+1) extra} (b : JointSchedule.{0} scales (E+1) dlog Q A B j)

/-- At the selected batch size, depth and epoch count, the length-only task
is the physical layout above the reserved geometry table. Its marked sites
and description size come from the actual initial seed. Its two scalar blocks
are the paid entries followed by the cube entries. -/
theorem JointSchedule.frozenSignedTask_eq_selected {k r R rw d T cells : ℕ} {α ξ : ℝ}
    (size headerFactor : ℕ) (initial : StartupArena) (dir : Directory.Layout)
    (reserve ceiling outputs field : ℕ) (dirs : GeometryDirectories)
    (batch : r = stretch b.ρ (k+1)) (groups : R = b.physical.teamsPred (k+1))
    (wordSize : rw = b.physical.word (k+1)) (depthEq : d+1 = CoverScale.initialDepth (Epoch.Cube D) r (k+1))
    (time : T = epochs scales.τ (k+1)) (alpha : α = (scales.α : ℝ)) (rate : ξ = (scales.τ : ℝ)/5)
    (number : (Epoch.Cube D → Deck (EnrichedOuter.depth schedule (d+1) T+1)) ≃ Fin cells) :
    b.frozenSignedTask cube (k+1) k size headerFactor initial dir reserve ceiling outputs field dirs =
      let V := CoverScale.sites (Epoch.Cube D) (d+1)
      let axes := Fintype.card (Epoch.Cube D)
      let arenaBase := Allocation.stop (initial.next+7*dir.candidates) reserve ceiling outputs field rw
      let cubeArena := (CubeArena.selectedSizes arenaBase (_root_.OAI.Computability.BorderVNP.Cube.alphabet α (k+1))
          ((R+1)*exterior ξ r (k+1)) cells ((boundary schedule (d+1) T).edges+4*((R+1)*V))
          dir.candidates (R+1) r (k+1) reserve).selected cube.pred cube.b cube.h cube.copies cube.width
      let parameters := physicalParameters cubeArena dirs (k+1) ((EnrichedOuter.fan schedule)^T*V)
          (DeckGrid.seedSiteCapacity (k+1) r axes d) (pairedTableParameters (k+1) size) (Nat.clog 2 (r*(2*k+1)+1))
          (Fintype.card (paid.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)) rw
          (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget
            (DeckGrid.seedBoxCapacity (k+1) r axes d (Fintype.card (DeckGrid.Direction axes))))
      SignedTaskArena.Layout.mk cubeArena (cube.cubeID paid) parameters := by
  have count : CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth schedule (d+1) T) = cells := by
    simpa only [CoverScale.sites,Fintype.card_fin] using Fintype.card_congr number
  subst r R rw T α ξ cells
  dsimp only [JointSchedule.frozenSignedTask]
  rw [←depthEq]
  rfl

/-- The gap before the opaque private descriptions has the same quadratic
length on the scheduled signed task as on the deployed one. -/
theorem JointSchedule.frozenSignedTask_privateGap (n l size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (reserve ceiling outputs field : ℕ) (dirs : GeometryDirectories) :
    (b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling outputs field dirs).p.privateGap = n^2 := rfl

end Diagonal

end BorderVNP
end Computability
end OAI

end
