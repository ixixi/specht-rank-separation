module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0406B
public import OAI.Computability.BorderVNP.PlaneProof.S0367
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part01
public import OAI.Computability.BorderVNP.PlaneProof.S0407
public import OAI.Computability.BorderVNP.PlaneProof.S0342
public import OAI.Computability.BorderVNP.PlaneProof.S0392
public import OAI.Computability.BorderVNP.PlaneProof.S0376
public import OAI.Computability.BorderVNP.PlaneProof.S0375
public import OAI.Computability.BorderVNP.PlaneProof.S0407B
public import OAI.Computability.BorderVNP.PlaneProof.S0368

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedHistorySeedWord

/-! # Word fits for the actual grouped bottom grid and its full birth payload -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Packing Shortening PublicCapacity Diagonal Diagonal.ExternalSew
open TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

local notation "axes" => Fintype.card (Cube D)
local notation "degree" => Fintype.card (DeckGrid.Direction axes)

/-- The actual per-tile initial record budget, including the one-copy
factor table, repeated evaluation slab and every private delivery. -/
noncomputable def initialMass (n r d copies headerFactor : ℕ) : ℕ :=
  let cap := DeckGrid.seedBoxCapacity n r axes d degree
  let dB := DeckGrid.seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
  DeckGrid.baseMass degree cap (DeckGrid.seedChannelWidth n r axes d) copies dB

set_option maxHeartbeats 800000 in
/-- The chosen one-copy descriptor, repeated width and all tile addresses fit
before the verifier's private witness is supplied. -/
theorem eventually_initial_words {a x : ℕ} (scales : EpochScales S a x) (headerFactor : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let d := CoverScale.initialDepth (Cube D) r n-1
      let copies := TeamScales.width n scales.α
      1+initialMass (D:=D) n r d copies headerFactor ≤ TeamScales.width n (1/2:ℝ) ∧
      GridHosts.tileCount axes d ≤ 2^(60*logWidth r n) ∧
      copies*DeckGrid.seedChannelWidth n r axes d < 2^(60*logWidth r n) := by
  let A := DeckGrid.seedPublicBase degree+12+810489*(11+2*degree)+(2*degree+1)+1
  obtain ⟨v,hv,record⟩ := eventually_seed_record_words S scales headerFactor A
  refine ⟨v,hv,?_⟩
  filter_upwards [record,eventually_offsets S scales,eventually_ge_atTop 1] with n haveBase offset hn
  intro r hr room gridDepth count
  let start := CoverScale.initialDepth (Cube D) r n
  let d := start-1
  let copies := TeamScales.width n scales.α
  let base := initialMass (D:=D) n r d copies headerFactor
  let H := DeckGrid.seedChannelWidth n r axes d
  let cap := DeckGrid.seedBoxCapacity n r axes d degree
  let dB := DeckGrid.seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have copies_pos : 1≤copies := Nat.le_floor (by simpa using Real.one_le_rpow hn' (by exact_mod_cast scales.alpha_pos.le))
  have depth_eq : d+1=start := by
    have hs : 1 ≤ start := Nat.succ_pos _
    dsimp only [d]; omega
  have hmass : base ≤ A*copies*(1+H+dB) := (DeckGrid.baseMass_scale n r axes d degree copies dB copies_pos).2
  have hbase := (haveBase r hr room base hmass).1
  have ufit : 2*n*r ≤ 2^(60*logWidth r n) :=
    (Nat.le_pow_clog (by decide : 1<2) _).trans
      (Nat.pow_le_pow_right (by decide) (by rw [←public_logWidth]; omega))
  have vtiles : GridHosts.tileCount axes d = CoverScale.sites (Cube D) start := by
    rw [←depth_eq]
    simp only [GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  have vr := (offset r hr).2
  have nn : (n:ℝ)^(9/10:ℝ) ≤ n := by simpa using Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (9/10:ℝ)≤1)
  have vn : CoverScale.sites (Cube D) start ≤ r*n := by exact_mod_cast vr.trans (mul_le_mul_of_nonneg_left nn (by positivity))
  have hwidth : TeamScales.width n (1/2:ℝ) ≤ n := Nat.floor_le_of_le (by
    simpa using Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/2:ℝ)≤1))
  have hH : copies*H ≤ base := by
    have vH := Nat.le_mul_of_pos_left H (show 1 ≤ 2*degree+1 by omega)
    change copies*H ≤ DeckGrid.baseMass degree cap H copies dB
    unfold DeckGrid.baseMass
    exact (Nat.mul_le_mul_left copies (vH.trans (Nat.le_add_left ..))).trans (Nat.le_add_left ..)
  have nfit : n≤2*n*r := by nlinarith only [Nat.mul_le_mul_left n hr]
  exact ⟨hbase,vtiles.le.trans (vn.trans ((show r*n≤2*n*r by nlinarith only [Nat.zero_le (r*n)]).trans ufit)),
    (Nat.lt_of_le_of_lt hH (by omega : base<1+base)).trans_le (hbase.trans (hwidth.trans (nfit.trans ufit)))⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryNormalizedGridBirth

/-! # The wired verifier's physical birth records at the compiled grid boundary -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Packing.PhysicalEpochs Packing.DeckGrid
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction Shortening.PreparedBins
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n g d : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {state : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {ns ne np : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (copies dB : ℕ) {w : ℕ}

local notation "axes" => Fintype.card (Cube D)
local notation "N" => seedBundle G axes d order position copies
local notation "O" => Pins S (d+1) (SelectedSchedule.boundary S (d+1)) w
local notation "degree" => Fintype.card (Direction axes)
local notation "H" => seedChannelWidth n r axes d
local notation "cap" => seedBoxCapacity n r axes d degree
local notation "expanded" => baseMass degree cap H copies dB

/-- The actual birth fields, with the grouped grid's channel row numbers and block ordinals. -/
noncomputable def seedBirthFields : Bool → RecordData N :=
  W.seedFields position code siteID edgeID portID (groupedGridRows G axes d order position copies).edge
    (Equiv.refl _).toEmbedding copies dB

set_option maxHeartbeats 1500000 in
/-- Install the true wired verifier's grouped seed and its sparse and expanded physical
birth fields. The same two-gate frame works for every private witness, descriptor
code, fine row numbering, factor table and input. -/
theorem exists_seed_birth_frame (σ : Type) [Fintype σ] (fit : GridHosts.tileCount axes d ≤ 2^w)
    (small : copies*H < 2^w) (budget : ℕ → ℕ) (mass : expanded ≤ 1+budget 0) :
    ∃ base : Frame σ (O 0), base.size ≤ 2 ∧
    ∀ {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D axes d order state)
      (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
      {ns ne np : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
      (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
      (table : (N).Tables K) (x : σ → Bool),
      let fields := seedBirthFields W position code siteID edgeID portID copies dB
      let bottom := seedState S G d order position copies table (base.eval x)
      Good budget 0 bottom ∧ SiteCap bottom.route (fields false) false (seedPublicBase degree) ∧
        SiteCap bottom.route (fields true) true expanded := by
  let channels := (groupedGridRows G axes d order position copies).edge
  let groups := (Equiv.refl (Fin (GridHosts.tileCount axes d))).toEmbedding
  obtain ⟨base,cost,ready⟩ := exists_seed_frame S G d order position copies σ fit small
  refine ⟨base,cost,?_⟩
  intro g len state W code ns ne np siteID edgeID portID table x fields bottom
  constructor
  · apply ready table x budget (fields true).prior (fields true).payload
    intro v
    have h := (W.seedFields_cell position code siteID edgeID portID channels groups copies dB v).2.trans mass
    exact (seed_localRecords G axes d order position copies true (fields true).prior (fields true).payload v).ge.trans
      (Nat.le_of_add_le_add_left h)
  · let native := seedRoutes S G d order position copies table
    let coord := GridShape.coordinate (d := d+1) (factorEnum D).symm
    let ht := W.seedFields_siteCap position code siteID edgeID portID channels groups copies dB table native coord
      (seed_origin S G d order position copies table)
    let tested (f : Fintype (Fin (GridHosts.tileCount axes d))) :=
      @SiteCap D K _ _ f _ _ _ _ bottom.pack bottom.route (fields false) false (seedPublicBase degree) ∧
      @SiteCap D K _ _ f _ _ _ _ bottom.pack bottom.route (fields true) true expanded
    exact (congrArg tested (Subsingleton.elim (portFintype (k := fan S) (P := Fin (GridHosts.tileCount axes d)) (b := 0))
      (Fin.fintype (GridHosts.tileCount axes d)))).mpr ht

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkHorizon

/-! # Uniform site rectangles and expanded-record word budgets for the width compiler -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows
open Packing PublicCapacity EnrichedOuter InheritedBank TeamScales
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
variable {start T w : ℕ}

/-- The site identifiers needed by the inherited-width compiler. They depend solely on
the public schedule and its allocated rectangles. -/
structure WidthRanges (S : SiteSchedule e) (start T w : ℕ) : Prop where
  initial : ∀ t, t<T → (before S start t 0).sites ≤ 2^w
  successor : ∀ t, t<T → ∀ i : Fin S.rounds, (before S start t (i.val+1)).sites ≤ 2^w

/-- The actual selected range certificate supplies the site word fits. -/
theorem WidthRanges.of_ranges {r n : ℕ} {den cut : Fin S.rounds → ℕ}
    (ranges : ∀ t, t<T → ∀ i : Fin S.rounds, Ranges S r n start t i (den i) (cut i)) :
    WidthRanges S start T (60*logWidth r n) :=
  ⟨fun t ht => (boundary_fits S (ranges t ht)).1,
   fun t ht i => (ranges t ht i).words.2.2.2.2.2.2.1⟩

/-- The selected site directory has one slot for each template birth at each actual seed.
The seed cardinality here is the cardinality of the source node's literal index type. -/
theorem width_rectangle (deep : S.floor+1+S.drop*T ≤ start) {t : ℕ} (ht : t<T) (i : Fin S.rounds) :
    (before S start t (i.val+1)).sites = siteCapacity e (S.fanIn*(before S start t i.val).sites)
      (Fintype.card (PublicDenseReceipt.Seed (S.source.pattern i).bins
        (S.source.asPath.depth S.last (S.high (offset S start t)) (i.val+1)))) := by
  change _ = siteCapacity e _ (S.source.stageSeeds S.last (S.high (offset S start t)) i)
  rw [stageSeeds_offset S deep ht i,before_next]
  rfl

/-- Expanded budget at a partial internal depth, including the initial true subdivision. -/
noncomputable def widthBudget (B j : ℕ) : ℕ :=
  (1+∑ i, loadMultiplier e*(S.source.pattern i).record*S.fanIn)^j*
    (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B)

/-- One positive true budget per internal depth. -/
theorem widthBudget_pos {B : ℕ} (hB : 0<B) (j : ℕ) : 0 < widthBudget S B j := by
  unfold widthBudget
  positivity

/-- The fixed budget grows by at least the measured multiplier of this one active stage. -/
theorem widthBudget_step (B : ℕ) (i : Fin S.rounds) :
    loadMultiplier e*(S.source.pattern i).record*S.fanIn*widthBudget S B i.val ≤ widthBudget S B (i.val+1) := by
  let f := fun a : Fin S.rounds => loadMultiplier e*(S.source.pattern a).record*S.fanIn
  have one : f i ≤ 1+∑ a, f a :=
    (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
  apply (Nat.mul_le_mul_right (widthBudget S B i.val) one).trans_eq
  unfold widthBudget
  rw [pow_succ']
  dsimp only [f]
  ac_rfl

/-- All partial internal depths fit the same horizon-wide bound. -/
theorem widthBudget_horizon (B : ℕ) {t j : ℕ} (ht : t<T) (hj : j ≤ S.rounds) :
    widthBudget S (S.publicProgramFactor^t*B) j ≤ S.publicProgramFactor^T*B := by
  have step := S.partialProgramFactor_le j hj (S.publicProgramFactor^t*B)
  have pos : 0 < S.publicProgramFactor := by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor epochRecordFactor
    positivity
  apply step.trans
  rw [←Nat.mul_assoc,←pow_succ']
  exact Nat.mul_le_mul_right B (Nat.pow_le_pow_right pos ht)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenHookSaved

/-! # Physical image of the frozen hook schema on the actual dense saved run -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.HookTape

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile InheritedHook FrozenTape BankSite BankJoint BankPacket CellSparse DirectoryCircuit
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m old binBits w : ℕ} [NeZero D] {S : Type} [Fintype S] {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits))
variable (perm : Fin D → Equiv.Perm S)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))

variable {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {n sites np C d h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)

private noncomputable abbrev dense := densePack p slot
private noncomputable abbrev which := CutCircuit.denseBin p.layout slot bin
private noncomputable abbrev priorID := CutCircuit.denseRows p.layout slot
private noncomputable abbrev orient := positive ∘ (Names.denseSlot p.layout slot).symm
variable (q : Counts e (dense p slot) (which p slot bin) perm)
private noncomputable abbrev G := (output e (dense p slot) (which p slot bin) perm (orient p slot positive) first q).layout
variable (oldSite : (dense p slot).layout.Site ↪ Fin sites) (portID : P ↪ Fin np)
variable (cell : (G perm e p slot bin positive first q).Site → Fin C)
variable (aux : (G perm e p slot bin positive first q).Site → ℕ)

local notation3 "p₀" => dense p slot
local notation3 "b₀" => which p slot bin
local notation3 "old₀" => priorID p slot
local notation3 "or₀" => orient p slot positive
local notation3 "G₀" => G perm e p slot bin positive first q
local notation3 "sID" => siteRows e p₀ oldSite seed
local notation3 "eID" => outputRows e p₀ b₀ perm or₀ first q old₀ seed

/-- On every actually represented old saved pack, the source order is the real
sparse cable order and the cut operands are supplied by the shared live cut pass.
The immutable hook schema recovers the complete tagged terminal block. -/
theorem saved_at_terminal (hc : ComputesCuts (m := m) pop binCode perm cut) (x : σ → Bool)
    (hpop : PublicPopulation.Represents pop p.layout bin slot binCode x) (htotal : ∀ a,count p.layout bin a < 2^w)
    (hwidth : ∀ z,value (x ∘ pop.width (slot z)) = p.layout.width z)
    (rep : Represents G₀ cell aux sID eID portID F x) (room : ∀ v,incoming G₀ v < 2^w)
    (mask : ∀ k,x (occupied k) = true ↔ k ∈ Set.range eID)
    (a : S) (t : Fin D × Bool) (hone : 1 < 2^w)
    (hcount : value (fun k => counts.eval x (a,none,k)) = blocks (p₀).layout b₀ perm m a)
    (fit : ∀ z : {z : (p₀).layout.Edge // b₀ z = some (perm t.1 a)},
      Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*blocks (p₀).layout b₀ perm m a +
        incoming G₀ ((G₀).dst (seedHook e p₀ b₀ perm a t.1 z (decide (or₀ z.val = t.2)))) +
        count (p₀).layout b₀ (perm t.1 a) < 2^w) :
    (schema old D w).atSite ((asTape (native e seed F counts cut occupied)).eval x)
      (F.sites (sID (seedSite e p₀ b₀ perm or₀ first q a (.inr (.inl t))))).val =
      (InheritedProfile.hookRows e p₀ b₀ perm or₀ first q a sID eID portID (fun a => (binCode a).val) t).map marked :=
  at_terminal e seed F counts cut occupied p₀ b₀ perm or₀ first q oldSite old₀ portID cell aux rep mask room
    (fun a => (binCode a).val) a t (eligible_sparse_order p bin perm slot a t.1) hone hcount
    (fun z col => saved_cut pop binCode perm cut p slot bin hc x hpop htotal hwidth _ z _ col) fit

end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNamedCarry

/-! # Executable child history carry on the physical saved site rectangle

The public circuit is chosen before the child states and histogram. Its
only input wires are aliases for the immutable child tapes. The selected
histogram determines the actual receiving site's directory address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open VPVNP.VerifierNetwork
open scoped Classical

variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] {k s d w : ℕ}
    (oldRoom : s ≤ 2^d) (newRoom : k*s ≤ 2^w) (childPin : Fin k × Pins R B d → σ)

/-- Public gate sequence for rekeying and preserving all child tapes in one
common input array. The aliasing step has no Boolean gates. -/
noncomputable def carryFrame : Frame σ (Pins (Fin k × R) (Fin k × B) w) :=
  parallelFramePins ((exists_carry (Row := R) (Payload := B) (Fin.castLEEmb oldRoom)
    (Fin.castLEEmb newRoom)).choose.subst (Frame.initial childPin))

/-- Each child pays only its owner-key lookup. Reindexing the pins introduces
no additional gates, even when the common input also carries geometry. -/
theorem carryFrame_size :
    (carryFrame oldRoom newRoom childPin).size ≤ 1+k*lookupCost s (Fintype.card R) d w := by
  simpa only [carryFrame,parallelFramePins,Frame.select_size,Frame.subst_size,
    Frame.initial_size,Nat.zero_add] using
    (exists_carry (Row := R) (Payload := B) (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom)).choose_spec.1

end Packing.Inherited.FrozenTape

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.StaticRows
open Epoch Epoch.Round Shortening.CombiningStep Packing Packing.Inherited Inherited.FrozenTape
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000

variable {D m b k last high w d : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e)
    {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (S : Schema R B)
    (oldRoom : V i.val ≤ 2^d)
    (physicalFit : siteCapacity e (k*V i.val) (Fintype.card (Shortening.PublicDenseReceipt.Seed
      (path.pattern i).bins (path.asPath.depth last high (i.val+1)))) ≤ 2^w)
    (childPin : Fin k × Pins R B d → σ) (x : σ → Bool)
    (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)

local notation3 "st" => r.program.stage i c
local notation3 "seed" => (r.directorySeed i).toEmbedding
local notation3 "site₁" => siteRows e (st).input (parallelName fun j => (c j).val.names.sites) seed

include q in
set_option backward.isDefEq.respectTransparency false in
/-- Every carried row is the row of the genuine old child at the address of
the saved physical directory. The fresh sites receive empty carried sections.
The circuit and its size bound are uniform in both child choices and histogram. -/
theorem carried_tape
    (image : ∀ j : Fin k, S.Image (fun pin => x (childPin (j,pin))) ((c j).val.names.sites.trans Fin.valEmbedding)
      (fun v => (old j v).program)) :
    let newRoom := (Nat.le_add_right _ _).trans physicalFit
    (S.parallel k).Section ((carryFrame oldRoom newRoom childPin).eval x)
      ((site₁).trans ((Fin.castLEEmb physicalFit).trans Fin.valEmbedding))
      (carriedRows e (st).input (fun z => (old z.1 z.2).program)) := by
  intro newRoom
  let pass := exists_carry (Row := R) (Payload := B) (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom)
  let frame := pass.choose
  have h := carried_section r i c q S oldRoom newRoom frame pass.choose_spec.2 (x ∘ childPin)
    (fun j v => (old j v).program) image
  have bitsEq : (carryFrame oldRoom newRoom childPin).eval x = (frame.eval (x ∘ childPin)) ∘ parallelPin := by
    funext z
    simp only [carryFrame,parallelFramePins,Frame.select_eval,Frame.subst_eval,Function.comp_apply]
    exact congrArg (fun y => frame.eval y (parallelPin z)) (funext fun _ => Frame.initial_eval _ _ _)
  have keyEq : ((r.directory i c q).sites.trans Fin.valEmbedding) =
      ((site₁).trans ((Fin.castLEEmb physicalFit).trans Fin.valEmbedding)) := by
    apply DFunLike.ext
    exact (r.directorySeed_spec i c q).1
  rw [bitsEq,← keyEq]
  exact h

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkJointImage

/-! # Genuine lineage readback on the assembled geometry and width kernel -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicEndpoints
open Epoch Epoch.Round Cover PackedHistoryCircuit PackedHistoryCircuit.Normalized InheritedBank
open VPVNP.VerifierNetwork
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0376 (shape)
open scoped Classical BorderVNP.Epoch.Cube

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {D m k V E n np w d lev : ℕ} [NeZero D] {K Bin P B Old : Type} [Field K] [Fintype Bin] [Fintype P]
variable [Fintype B] [Fintype Old] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K (Cube D) d}
variable (e : PaidIdentity K D m) (s : Stage m Bin lev child) (q : s.Index e)
variable (old : ∀ i, Site.Programs (child i).pack.layout) (names : ∀ i, (child i).pack.layout.Site ↪ Fin V)
variable (pdir : Directory (s.result e q) (siteCapacity e (k*V) n) E)
local notation3 "Seeds" => ((Cube D → Deck (lev+1)) × Bin)
variable (seed : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n) (p : Ports np) (port : P ↪ Fin np)
variable (binName : ((Cube D → Deck (lev+1)) × Bin) → ℕ) (position : e.Entry → ℕ)
local notation3 "sites" => siteCapacity e (k*V) n
local notation3 "nextPorts" => p.parallel k V
local notation3 "portRows" => Parallel.portRows k port
local notation3 "next" => s.privatePrograms e q old pdir.sites pdir.cables portRows binName position
local notation3 "saved" => ((s.result e q).dense pdir.cables).pack.layout
variable (siteFit : siteCapacity e (k*V) n ≤ 2^w)
variable (geom : Frame ((Fin k × Old) ⊕ (((Cube D → Deck (lev+1)) × Bin) × Fin e.count × Fin w)) (SavedPins B (siteCapacity e (k*V) n) E w ⊕ Unit))
variable (y : Fin k → WithWidths Old V w → Bool) (room : ∀ t, s.matched t < 2^w)
local notation3 (prettyPrint := false) "guess" => NamedReceipt.word s room q
local notation3 (prettyPrint := false) "x" => Sum.elim (fun z : Fin k × WithWidths Old V w => y z.1 z.2) guess
local notation3 (prettyPrint := false) "prior" => Sum.elim (fun z : Fin k × Old => y z.1 (.inl z.2)) guess
local notation3 (prettyPrint := false) "f" => jointNode (k := k) (V := V) (E := E) (w := w) (B := B) (Old := Old) e seed (nextPorts).host (nextPorts).width siteFit geom

include geom in
/-- Both true program fields appear at their actual saved site, and the
geometry is exactly the preceding physical pass. Static external pointer
provenance is propagated from the child rectangles. -/
theorem joint_image (site : pdir.sites = siteRows e s.input (parallelName names) seed)
    (input : ∀ i, Covers (names i) (fun v => (old i v).program.size) (assignedColumn true) (y i))
    (ready : PublicEndpoints.Represents saved pdir.dense.sites pdir.dense.cables pdir.dummy
      (fun z : Inputs B sites E w w => geom.eval prior (.inl (.inr (.inr z)))))
    (ports : ∀ i, p.Reads (child i).pack.layout (names i) port)
    (width : ∀ i, p.width i < 2^w) (holes : ∀ i ∉ Set.range port, p.width i = 0)
    (data : ∀ i, RecordData (child i).pack.layout) {C T : ℕ} (hT : 0<T) (cert : s.RecordFactor e C)
    (cap : ∀ i, RecordsWithin (child i) (data i) true T)
    (charge : ∀ i v, (old i v).program.publicNodes ≤ (data i).prior v ∧ (old i v).program.expandedLoad ≤ (data i).payload v)
    (word : 2*(loadMultiplier e*C*k*T) < 2^w) :
    ((fun z : SavedPins B sites E w => (f).eval x (.inl (.inl z))) = fun z => geom.eval prior (.inl z : SavedPins B sites E w ⊕ Unit)) ∧
      ∀ b, Covers pdir.dense.sites (fun v => if b then (next v).program.size else (next v).program.work)
        (assignedColumn b) ((f).eval x ∘ Sum.inl) := by
  let src := jointFields (k := k) (V := V) (w := w) (Old := Old) (A := Seeds) (B := B) (E := E) e (nextPorts).host (nextPorts).width siteFit
  let full : WidthInput Old Seeds k V e.count w ⊕ (SavedPins B sites E w ⊕ Unit) → Bool := Sum.elim x ((shape (k := k) (V := V) (n := n) (E := E) (w := w) (A := Seeds) (B := B) (Old := Old) e geom).eval x)
  have hg : (shape (k := k) (V := V) (n := n) (E := E) (w := w) (A := Seeds) (B := B) (Old := Old) e geom).eval x = geom.eval prior := by
    funext z
    simp only [shape,Frame.subst_eval]
    congr 1
    funext t
    rcases t with t | t <;> simp only [Frame.initial_eval,Sum.map_inl,Sum.map_inr,Sum.elim_inl,Sum.elim_inr,id_eq]
  have selected (i j) : full (src.child (i,j)) = y i (.inr (j.1,true,j.2)) := rfl
  have oldRead (i) : Covers (names i) (fun v => (old i v).program.size)
      (Frame.initial fun z => src.child (i,z)) full :=
    (input i).of_bits (fun _ _ => by simp only [Frame.initial_eval,assignedColumn,selected])
  have ep : PublicEndpoints.Represents saved pdir.dense.sites pdir.dense.cables pdir.dummy (full ∘ src.saved) := by
    have eq : full ∘ src.saved = fun z => geom.eval prior (.inl (.inr (.inr z))) := by
      funext z
      exact congrFun hg (.inl (.inr (.inr z)))
    rwa [eq]
  have hp := Ports.sewn e s q names seed pdir p port site ports holes
  have hz := node_installed e s q old names pdir seed portRows binName position src room full site oldRead rfl ep
    hp.attach hp.size (fun i => width (finProdFinEquiv.symm i).2) hp.hole data hT cert cap charge word
  constructor
  · funext z
    have h := Retained.joint_geometry (Frame.initial id) (shape (k := k) (V := V) (n := n) (E := E) (w := w) (A := Seeds) (B := B) (Old := Old) e geom) (node e seed src) x z
    have hx : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
    rw [hx,hg] at h
    exact h
  · intro b
    have he (i j) : (assignedColumn b).eval ((f).eval x ∘ Sum.inl) (i,j) =
        (column (node e seed src) b).eval full (i,j) := by
      simp only [assignedColumn,Frame.initial_eval,Function.comp_apply,column,Frame.select_eval]
      exact jointNode_words (k := k) (V := V) (E := E) (w := w) (B := B) (Old := Old) e seed (nextPorts).host (nextPorts).width siteFit geom x i b j
    cases b
    · exact hz.1.of_bits (he · ·)
    · exact hz.2.of_bits (he · ·)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenEdgeRectangle

/-! # Cable capacity of the actual selected seeded public stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Shortening Shortening.StaticRows Packing EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
variable {start T : ℕ} (deep : S.floor+1+S.drop*T ≤ start) {t : ℕ} (ht : t<T)

include deep ht in
/-- The saved cable rectangle contains exactly the statically allocated retained and seed slots. -/
theorem tapeEdgeRectangle (i : Fin S.rounds) :
    (before S start t (i.val+1)).edges = edgeCapacity e (S.fanIn*(before S start t i.val).edges)
      (Fintype.card (PublicDenseReceipt.Seed (S.source.pattern i).bins
        (S.source.asPath.depth S.last (S.high (offset S start t)) (i.val+1)))) := by
  change _ = edgeCapacity e _ (S.source.stageSeeds S.last (S.high (offset S start t)) i)
  rw [stageSeeds_offset S deep ht i,before_next]
  rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end
