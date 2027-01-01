module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0489B
public import OAI.Computability.BorderVNP.PlaneProof.S0381
public import OAI.Computability.BorderVNP.PlaneProof.S0481B
public import OAI.Computability.BorderVNP.PlaneProof.S0489
public import OAI.Computability.BorderVNP.PlaneProof.S0488B
public import OAI.Computability.BorderVNP.PlaneProof.S0434
public import OAI.Computability.BorderVNP.PlaneProof.S0418B
public import OAI.Computability.BorderVNP.PlaneProof.S0487
public import OAI.Computability.BorderVNP.PlaneProof.S0456B
public import OAI.Computability.BorderVNP.PlaneProof.S0490

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenAttachedOperandBounds

/-! # Address and record bounds on the attached hosts of the signed terminal emitter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar EnrichedOuter TeamScales
open Inherited InheritedBank CellAddresses ExternalSew.FieldExport ExternalSew.GridHosts
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies header Q : ℕ} (plan : SeedPlan S n r d T copies header Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {key : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation3 (prettyPrint := false) "leaf" => plan.frozenLeaf G order position W tag sites edges ports table x
local notation3 (prettyPrint := false) "geometry" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "seed" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geometry

local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation "K₀" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "B₀" => initialMass (D:=D) n r d copies header
local notation "key₀" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation "scale₀" => S.publicProgramFactor^T * B₀
local notation "coeff" => (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
local notation "cap₀" => 15*scale₀
local notation "scalar₀" => max (max (max 2 (max copies K₀)) (coeff*(scale₀+1))) (max 1 cap₀)
local notation "B" => boundaryShape S (d+1) T

variable (seeds : ∀ h, ∀ i : Fin S.rounds,
    ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ) {C : ℕ}
    {R t₁ pins₁ ell inner₁ : ℕ} {Wire : Type}
    (G₁ : Wiring R r t₁ pins₁ ell inner₁ n Wire)
    (count : (fan S)^T*copies=R+1)
    (hp : (fieldSewParams G₁ (Fintype.card (Cube D)) d).Valid)
    (code : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin C)
    (hm : 0 < m)


local notation3 (prettyPrint := false) "oldPort" => Flat.portRows T (privatePorts S key₀ T)
local notation3 (prettyPrint := false) "rows" => plan.compiled.privateSiteRows key₀ seeds
local notation3 (prettyPrint := false) "old" q => (M).terminalPrivatePrograms rows number leaf seed q
local notation "p₁" => fieldSewParams G₁ axes d
local notation "g₁" => GridHosts.inputBlockWidth r n axes d
local notation3 (prettyPrint := false) "limit" => max cap₀ (B).sites+scalar₀+1

include hm in
/-- Room and validity for the private scalar fields on the address frame's
actual attachment rule. They are expressed on precisely the network, current
cell map, merged edges, grouped ports and local programs used by the frozen
terminal emitter. The output number of a real cell is needed only on
occupied row addresses. -/
theorem frozen_attached_packet_bounds {word gadgets : ℕ}
    (room : limit < 2^word) (counts : cap₀+gadgets*word ≤ 2^word)
    (installed : (leaf).val.pack.layout = (wiredGrid G₁ axes d order position).groupedRepeat
      (fun _ : Fin tiles => GridHosts.inputBlockWidth r n axes d) order copies)
    (q : (packHistory leaf (M).epoch T).Index) (dir : Directory.Layout) (sitePos : 0<(B).sites) :
    let state := ((packHistory leaf (M).epoch T).term q).val
    let before := (flattenPack T state.pack).layout
    let attached := attachedHosts G₁ Fintype.card_pos count before
    let lane := groupedLane G₁ tiles Fintype.card_pos ((fan S)^T) copies count
    let merged := mergedEdges p₁ hp state.rows.edge
    let ports := (finProdFinEquiv : FreeBlock R tiles ≃ Fin ((R+1)*tiles)).toEmbedding
    let net := finalLayout p₁ attached
    let progs := SewnField.sewnPrograms before lane attached.bundle (fun _ : FreeBlock R tiles => g₁)
      (freeLane hp.block (gridRoom G₁ Fintype.card_pos)) attached.groupOwner (attached.groupAligned hp.block (gridRoom G₁ Fintype.card_pos))
      state.rows.edge oldPort merged ports (old q)
    let cell := fun v => code (reduceMove (EnrichedOuter.depth S (d+1) T) (state.route.origin v))
    let stack := fun c => guessedSize net cell c+siteSize net cell c (fun v => (progs v).program.size)+suppliedSize net cell c
    (∀ c, stack c < 2^word) ∧ (∀ c, stack c+gadgets*word ≤ 2^word) ∧
      (∀ c, stack c ≤ cap₀) ∧
      ∀ (owner : Fin (B).sites → ℕ), (∀ v, owner (state.rows.site v)=(cell v).val) →
        ∀ (c : Fin C) reports, ∀ rec ∈ (FinalCell.directory owner net (fun v => (cell v).val) state.rows.site
          merged ports (fun v => (progs v).program) c.val reports).records, CellSparse.Packet.RecordFields rec limit := by
  intro state before attached lane merged ports
  have same : attached = enrichedBlockHosts G₁ axes d order position count M leaf installed q :=
    enrichedBlockHosts_attached G₁ axes d order position count M leaf installed q
  rw [same]
  intro net progs cell stack
  have all := plan.frozen_signed_packet_fields G order position W tag sites edges _ table x seeds number oldPort
    G₁ count hp code hm installed q dir sitePos
  have cap : cap₀ < 2^word := (le_max_left cap₀ (B).sites).trans_lt
    ((Nat.le_add_right _ scalar₀).trans_lt ((Nat.le_add_right _ 1).trans_lt room))
  exact ⟨fun c => (all.1 c).trans_lt cap,fun c => (Nat.add_le_add_right (all.1 c) _).trans counts,all.1,all.2⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteTeamOwners

/-! # Common source and receiving teams in the native schedules of all processors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube LocalRow CubeArena Transmission

variable {R w : ℕ} {T : Type*} (team : T → Fin (R+1)) (ref : T) (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    (saved : T → ℕ) (selected orig final : T → ℕ → ℕ)

local notation "input" => fun u => powerHeaderImage a (saved u) (selected u)
local notation "group" => fun (u : T) (g : Fin a.header.d) => TeamNative.owner R (GroupWeights.Layout.weight (weightLayout a frame axis.val) ((input) u)) (Fin.val g)
local notation "owner" => fun (u : T) => a.receivingOwner frame axis R ((input) u)

/-- Physical owner comparison for two exterior inputs or two different teams.
Only the stored true declaration and the actual chosen label and incoming demand at
each cell must agree with the designated reference execution. -/
theorem native_exterior_owners (pub : T → Arg → ℕ)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) (axes : a.header.a = a.n+1) (positive : 0 < a.header.d)
    (native : ∀ u, NativeEntry a frame controls axis R ((input) u) (orig u) (final u))
    (sources : ∀ u, DirectorySources a frame controls axis
      (fun mem => a.ScannerWords frame (team u).val axis.val (fun g => ((group) u g).val) (pub u) mem rows) w (final u))
    (labels : ∀ u c, c < a.cells → selected u (a.publicBase+c)=selected ref (a.publicBase+c) ∧
      selected u (a.demands+c)=selected ref (a.demands+c)) :
    ∀ u, (group) u = (group) ref ∧ ∀ c < a.cells, (owner) u c = (owner) ref c := by
  have stored (u : T) := (native u).stored_rows a frame axis R (sources u) rows axes (fun _ words => words.table)
  intro u
  have same (c : ℕ) (hc : c < a.cells) := labels u c hc
  have inputSame (c : ℕ) (hc : c < a.cells) :
      (input) u (a.publicBase+c)=(input) ref (a.publicBase+c) ∧ (input) u (a.demands+c)=(input) ref (a.demands+c) := by
    obtain ⟨lu,du⟩ := cell_words_after_header a (selected u) (saved u) c hc
    obtain ⟨lz,dz⟩ := cell_words_after_header a (selected ref) (saved ref) c hc
    exact ⟨lu.trans ((same c hc).1.trans lz.symm),du.trans ((same c hc).2.trans dz.symm)⟩
  have owners := common_owners a frame axis R positive rows (stored u) (stored ref) inputSame
  exact ⟨funext owners.2.1,owners.2.2⟩


end RoutingISA.Evaluator

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube LocalRow CubeArena Transmission

variable {R w : ℕ} (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    (saved : Fin (R+1) → ℕ) (selected orig final : Fin (R+1) → ℕ → ℕ)

local notation "input" => fun u => powerHeaderImage a (saved u) (selected u)
local notation "group" => fun (u : Fin (R+1)) (g : Fin a.header.d) => TeamNative.owner R (GroupWeights.Layout.weight (weightLayout a frame axis.val) ((input) u)) (Fin.val g)
local notation "owner" => fun (u : Fin (R+1)) => a.receivingOwner frame axis R ((input) u)

/-- Each genuine team computes the same symbol owners and the same receiver for every placed cell.
The canonical assignment may consequently be read from team zero. The two inputs that must agree
across the actual label runs are the chosen label and total incoming demand at each cell. -/
theorem native_common_owners (pub : Fin (R+1) → Arg → ℕ)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) (axes : a.header.a = a.n+1) (positive : 0 < a.header.d)
    (native : ∀ u, NativeEntry a frame controls axis R ((input) u) (orig u) (final u))
    (sources : ∀ u, DirectorySources a frame controls axis
      (fun mem => a.ScannerWords frame u.val axis.val (fun g => ((group) u g).val) (pub u) mem rows) w (final u))
    (labels : ∀ u c, c < a.cells → selected u (a.publicBase+c)=selected 0 (a.publicBase+c) ∧
      selected u (a.demands+c)=selected 0 (a.demands+c)) :
    ∀ u, (group) u = (group) 0 ∧ ∀ c < a.cells, (owner) u c = (owner) 0 c :=
  native_exterior_owners (fun u => u) 0 a frame controls axis saved selected orig final pub rows axes positive
    native sources labels

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedPostWindows

/-! # The three capacities of a returning signed subtotal in the common clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open TeamScales CellPacketGeometry
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0488B (nat_le_ceiling nat_le_multiple_ceiling)

/-- The published source bits fit the public window, and the original powers
and actual square group scan fit the local window of this same length. -/
theorem post_window_capacities {n r R a D p d gates inputs outputs field w powers packetBits : ℕ} {α ξ : ℝ}
    (hn : 1≤n) (hr : 1≤r) (hR : 1≤R) (hξ : ξ≤1) (hw : 1≤w) (hb : 1≤field)
    (emitted : Total p d ≤ outputs)
    (geometry : GeometryAdviceRate.ticks gates inputs outputs field w+packetBits ≤ r*width n (95/100:ℝ))
    (slots : powers ≤ r) :
    let P := ⌈publicWork a α r n R⌉₊
    let L := ⌈localWork a D α ξ r n R⌉₊
    2^p+2^d ≤ P ∧ powers ≤ L ∧ (Routing.labelCount a α n)^2+exterior ξ r n+1 ≤ 2*L := by
  intro P L
  have sorted := (geometrySubarrays_le (k:=gates) (u:=inputs) hw hb emitted).1
  have words := (Nat.le_mul_of_pos_left (2^p+2^d) (Nat.succ_pos w)).trans sorted
  have positive : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have rx : r≤exterior ξ r n := Nat.le_mul_of_pos_right _
    (Nat.le_floor (by simpa using Real.one_le_rpow positive (sub_nonneg.mpr hξ)))
  have fit : (exterior ξ r n : ℝ) ≤ localWork a D α ξ r n R := by
    have factor : (1 : ℝ) ≤ (logWidth r n : ℝ)^D := one_le_pow₀ (by exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1)
    unfold localWork
    exact (le_add_of_nonneg_right (by positivity)).trans (le_mul_of_one_le_right (by positivity) factor)
  have paid := ((Nat.le_add_right _ packetBits).trans geometry)
  have pubBase : (r:ℝ)*(n:ℝ)^(19/20:ℝ) ≤ publicWork a α r n R := by
    unfold publicWork
    exact le_add_of_nonneg_right (by positivity)
  have column : (width n (95/100:ℝ):ℝ) ≤ (n:ℝ)^(19/20:ℝ) := by
    rw [show (95/100:ℝ)=19/20 by norm_num]
    exact Nat.floor_le (by positivity)
  have ticks : (GeometryAdviceRate.ticks gates inputs outputs field w:ℝ) ≤ publicWork a α r n R :=
    (Nat.cast_le.mpr paid).trans (by
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left column (Nat.cast_nonneg _)).trans pubBase)
  refine ⟨nat_le_ceiling ((Nat.cast_le.mpr words).trans ticks),slots.trans (rx.trans (nat_le_ceiling fit)),?_⟩
  apply nat_le_multiple_ceiling
  push_cast
  exact cubeUnits_le_localWork (a:=a) (D:=D) (α:=α) (ξ:=ξ) hn hr hR

end RoutingISA.Evaluator.ScheduleClock

namespace RoutingISA.SignedTaskArena

/-- Uniform bounds for the actual local accumulator, native power slots, two
projected output sorts and square scan in this frozen evaluator. -/
structure Layout.FinishWindows (task : Layout) (r w p d expBits exterior P L reader : ℕ) : Prop where
  slots : task.cube.teams*(task.p.parameters*expBits) ≤ r
  rectangle : 512*(task.cube.teams+1)*(task.dim+1)*(w+1)+(7+reader) ≤ r
  sorts : 2^p+2^d ≤ P
  powers : task.cube.teams*(task.p.parameters*expBits) ≤ L
  units : (task.cube.header.d^(task.cube.n+1))^2+exterior+1 ≤ 2*L

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteProfileSlottedFrame

/-! # Slotted writer operands on the true finite-field processor's prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open PackedHistoryCircuit Packing RoutingOutputs

private theorem pin_frame_of_core {w : ℕ} (B : PacketOperands) (other : Arg → Word w)
    (m : Memory w) (fitted : B.Fits w)
    (read : ∀ j : Fin 31, m (((B.bank other) 0).val+j.val)=(B.bank other) (Fin.ofNat 32 (j.val+1))) :
    Pins.Frame B.layout (readings (B.bank other)) (readings m) := by
  let pub := B.bank other
  have atWord (j : ℕ) (hj : j<31) : frameField (readings pub) (readings m) j = frameField
      (fun _ => 0) (operand pub) j := by
    simpa only [frameField,readings,operand,Nat.zero_add,pub] using congrArg Fin.val (read ⟨j,hj⟩)
  have p := (B.packetFrame other fitted).pins
  exact ⟨(atWord 0 (by decide)).trans p.team,(atWord 1 (by decide)).trans p.teams,
    (atWord 2 (by decide)).trans p.processors,(atWord 3 (by decide)).trans p.literal,
    (atWord 4 (by decide)).trans p.link,(atWord 21 (by decide)).trans p.ibase,
    (atWord 22 (by decide)).trans p.hbase,(atWord 23 (by decide)).trans p.width,
    (atWord 24 (by decide)).trans p.starbase⟩

variable {R r lit link inner n w o nt ng : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (L : Routing.WireLayout (R+1) r link) (u : Fin (R+1))
variable (ext : Exterior R r link → Bool) (bank : Bank w)
variable (lib : Fin 8 → TeamSite.Macro Q Γ nt ng) (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)

set_option maxRecDepth 5000 in
/-- Read the actual pin frame, five native schedule pointers and three writer
pointers on the intermediate private-placement memory of any finite exterior.
Only the immutable scalar choices are common between different exteriors. -/
theorem FrontReceipt.slotted_frame (task : SignedTaskArena.Layout) (D : Directory.Layout)
    (other : Arg → Word w) (extra : Fin 81 → Word w) (start pinClock fresh origin gap : ℕ)
    (headerBits : List Bool) (words : Fin o → ℕ) :
    let A := ProfileArena.arena G L ([] : List (Word w))
    let B := ProfileArena.operands G L ([] : List (Word w)) extra Fin.elim0 start u
    let params := core (withDemandBase (task.routeBank A.frame other) A.next) origin task.cube.cables task.cube.cells
    let pub := B.bank params
    let fields := G.processorFields u Fin.elim0 ext A.ibase A.hbase A.dense
    let pl := privateLayout A.frame origin task.cube.cables task.cube.cells D.entries D.description gap
    B.Fits w → A.next ≤ fresh → A.next ≤ origin → A.next < 2^w → task.cube.stop < 2^w →
    (extra 41).val=task.cube.hostDirectory →
    ∀ (z : Returns profileFront pub (TeamSiteEvents.macros lib fuel) bank (processorMemory fields w)),
      FrontReceipt G u ext A.ibase A.hbase A.dense L.header A.broadcastBase pub bank lib ret fuel z A.copied extra
        headerBits pinClock fresh origin words →
      ∀ placed : Memory w, pl.Image (readings z.val.2.2) D.entries (readings placed) →
      Pins.Frame B.layout (readings pub) (readings placed) ∧
      (∀ count, TablePointers (task.cube.table A.frame count) (readings placed)) ∧
      readings placed ((pub 0).val+8)=A.next ∧ readings placed ((pub 0).val+12)=task.cube.records ∧
      readings placed ((pub 0).val+72)=task.cube.hostDirectory := by
  intro A B params pub fields pl fitted freshLo originLo nextFit cubeFit host z receipt placed place
  have frame : (pub 0).val=A.frame := B.frameBase_word _ fitted
  have broadcast : A.frame+112 ≤ A.broadcastBase := by change A.frame+112 ≤ A.frame+112+A.copied; omega
  have lo : A.broadcastBase+L.header=A.ibase := rfl
  have endLo : A.ibase+A.count ≤ A.next := by change A.ibase+A.count ≤ A.ibase+A.count+A.count; omega
  have high : A.ibase ≤ A.hbase := Nat.le_add_right ..
  obtain ⟨_,hw,he⟩ := receipt.route_sources G u ext A.ibase A.hbase A.dense L.header A.broadcastBase pub bank
    lib ret fuel (frame ▸ broadcast) (by omega) (by omega) (endLo.trans freshLo)
  have low (j : ℕ) (hj : j<112) : placed ((pub 0).val+j) = z.val.2.2 ((pub 0).val+j) := by
    apply Fin.ext
    apply private_before_ends place
    dsimp only [bases]; omega
  have ordinary (j : Fin 31) := (low j.val (by have := j.isLt; omega)).trans (hw j)
  have pointers (c : ℕ) : TablePointers (task.cube.table A.frame c) (readings placed) := by
    apply pinnedTablePointers task B A.frame c other origin task.cube.cables task.cube.cells placed cubeFit
    intro i hi
    have lt : i<31 := by simp at hi; omega
    have raw := ordinary ⟨i,lt⟩
    rw [frame] at raw
    convert raw using 1
    simp at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
  have raw : (pub 9).val=A.next := Nat.mod_eq_of_lt nextFit
  have rawAt := congrArg Fin.val (ordinary (8 : Fin 31))
  have hostAt := congrArg Fin.val (he (41 : Fin 81))
  change (z.val.2.2 ((pub 0).val+31+41)).val=(extra 41).val at hostAt
  refine ⟨pin_frame_of_core B params placed fitted ordinary,pointers,rawAt.trans raw,?_,?_⟩
  · rw [frame]; exact (pointers 0).records
  · exact (congrArg Fin.val (low 72 (by decide))).trans (by rw [←host]; exact hostAt)

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorControlReportMatrix

/-! # Scalar reports at the original controlled receive banks

Every native scalar-report return preserves the previously delivered input of
each owned cell. Its fresh matrix follows that prefix in the global cell's
allocated receive bank. Both the lower public words and the later four-word
and six-word directories survive the report stores.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation

variable {w scalars digits : ℕ} {ctl : CellControlRows.Layout} {source : ℕ → ℕ}
variable {pre : BeforeTasks} {banks : CellBanks.Layout} {pub : Arg → Word w} {m : Memory w}
variable {mac : TeamOpcode.Macros w 8} {s : Bank w}
local notation "rows" => controlRows ctl source scalars digits
local notation "l" => allocatedLayout pre ctl.frame ctl.control scalars digits
local notation "Hist" => Returns prepareReports pub mac s m
variable (start : Start pub m (allocatedLayout pre ctl.frame ctl.control scalars digits)
  (controlRows ctl source scalars digits))
variable (inBank : ∀ i : Fin (controlRows ctl source scalars digits).length,
  (controlRows ctl source scalars digits)[i].InBank banks)
variable (count : banks.cells ≤ pre.bound.cells) (before : banks.bankStart+banks.cells*banks.stride ≤ pre.start)

include inBank count before in
/-- Recover an arbitrary report return's field matrices at the true global
cell's allocated tail, zero counters, and bit-major receive addresses. -/
theorem control_matrix_readback (F : Type*) [Fintype F] (fields : scalars = Fintype.card F)
    (x : Hist) (i : Fin (rows).length) :
    let r := rows[i]
    let mt := readings x.val.2.2
    let c := (start.matrixEquiv mac s F fields).symm x
    mt (pre.tailWidths+r.number) = digits*Fintype.card F ∧ mt (pre.counters+2*r.number) = 0 ∧
      mt (pre.counters+2*r.number+1) = 0 ∧ ∀ v k, mt (r.start+(finProdFinEquiv (k,v)).val) = (c i v k).toNat := by
  let c := (start.matrixEquiv mac s F fields).symm x
  have separated : rows[i].Separated (l) := row_separated_le (inBank i) count before
  have later (j : Fin (rows).length) (lt : i < j) (a : ℕ) (hit : ¬ rows[i].Outside (l) a) : rows[j].Outside (l) a :=
    row_apart_le (inBank i) (inBank j) count before (fun eq => lt.ne (controlRow_injective eq)) a hit
  have seen := start.matrixEquiv_readback mac s F fields c i separated later
  simp only [c,Equiv.apply_symm_apply] at seen
  simpa only [allocatedLayout] using seen

include start inBank before in
/-- All the old canonical bits of this same globally owned cell remain in
its supplied bank, immediately before the newly appended field report. -/
theorem control_matrix_prefix (x : Hist) (i : Fin (rows).length) (j : ℕ) (inside : j < rows[i].canonical) :
    readings x.val.2.2 (rows[i].base+j) = readings m (rows[i].base+j) := by
  apply start.output_outside
  intro k
  exact supplied_outside_of_banks (inBank i) (inBank k) before
    (fun eq => congrArg (fun j : Fin (rows).length => rows[j]) (controlRow_injective eq)) inside

include start inBank before in
/-- All words below the original receive banks survive every possible native
report history, including the public frame, geometry and owner columns there. -/
theorem control_matrix_low (x : Hist) (a : ℕ) (low : a < banks.bankStart) : readings x.val.2.2 a = readings m a := by
  apply start.output_outside
  intro i
  have base := (inBank i).2.1
  have lo : banks.bankStart ≤ rows[i].base := by rw [base]; exact Nat.le_add_right ..
  have tail : pre.tailWidths = pre.start := rfl
  have counts : pre.start ≤ pre.counters := by
    simp only [BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]
    omega
  simp only [Row.Outside,Row.start,allocatedLayout]
  omega

include start inBank count before in
/-- The four-word and six-word control tables and all later addresses survive
the report pass even when the public cell reservation has unused entries. -/
theorem control_matrix_directory (x : Hist) (a : ℕ) (high : pre.four ≤ a) : readings x.val.2.2 a = readings m a :=
  start.output_outside x a (fun i => beyond_four_outside_le (inBank i) count before high)

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end
