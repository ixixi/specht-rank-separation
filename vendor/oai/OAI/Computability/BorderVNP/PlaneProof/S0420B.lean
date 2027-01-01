module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0413
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part00
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part03
public import OAI.Computability.BorderVNP.PlaneProof.S0330
public import OAI.Computability.BorderVNP.PlaneProof.S0413B
public import OAI.Computability.BorderVNP.PlaneProof.S0332
public import OAI.Computability.BorderVNP.PlaneProof.S0341

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedSchedule

/-! # Concrete source receipt frames inside the simultaneous stretch schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing PackedHistoryCircuit.Normalized Packing TeamScales Epoch Cover
open PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical

universe u v w

variable {D m : ℕ} [NeZero D] {F : Type u} [Field F] {e : PaidIdentity F D m}

/-- The actual public word and row families at every chosen history level,
their verified node evaluations and the total number of gates and guess pins. -/
def selectedReceiptAt (S : SiteSchedule e) {a extra : ℕ} (s : EpochScales S a extra)
    (C p n r : ℕ) : Prop :=
  let T := epochs s.τ n
  let start := CoverScale.initialDepth (Cube D) r n
  let width := 60*logWidth r n
  ∀ (P : Fin T → Type) (bits : ∀ t, P t → ℕ),
    ∃ nodes : ∀ t : Fin T, Nodes S start t width,
      (∀ (t : Fin T) (i : Fin S.rounds),
        let high := S.high (EnrichedOuter.offset S start t)
        SourceTemplate.NodeRun.{u,v} (P := Shortening.Adaptive.Port S.fanIn (P t) i.val)
          (bits := Shortening.Adaptive.width (bits t) S.fanIn i.val)
          (S.source.pattern i) (S.source.stepDepth S.last high i) S.positiveFanIn (S.source.catalog (i.val+1))
          ((2*n*r)^2) (nodes t i)) ∧
      (∀ t i, kernelWork S (nodes t) i ≤ PackedHistoryCircuit.rowWork C (CoverScale.sites (Cube D) start)
        (logWidth r n) p ((before S start t i).parallel S.fanIn)) ∧
      (treeWork S.fanIn S.rounds T (fun t i => kernelWork S (nodes t) i):ℝ) < r*(n:ℝ)^(915/1000:ℝ)

/-- Choose the entire schedule after accounting for the proved cost of the
physical receipt frames. At each length the same batch supports those frames,
the exact private signed cell driver and the rounded parse and epoch offsets. -/
theorem exists_selected_physical_schedule (K : Type*) [Field K] (e : PaidIdentity F D m)
    (hm : 0 < m) (minimum : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule e, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{v} z) ∧
    ∀ extra : ℕ, ∃ s : EpochScales S (cube.pred+1) extra, ∃ C p : ℕ,
    ∀ E d Q A T B j H R k : ℕ, ∀ limit : ℝ, 0 < limit →
    ∃ b : JointSchedule.{w} s (E+1) (max d p) Q A B j, b.ω ≤ limit ∧
      AdmissibleRange b.ω (selectedReceiptAt.{u,v} S s C p) ∧
      AdmissibleRange b.ω (PrivateCellBudgetAt A T B j H R k) ∧
      ∀ cut : ℕ, ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
        LengthBudget b cut n ∧ selectedReceiptAt.{u,v} S s C p n r ∧ PrivateCellBudgetAt A T B j H R k n r := by
  obtain ⟨cube,hc,S,run,chooseScales⟩ := exists_physical_schedule.{w,v} K e hm minimum
  refine ⟨cube,hc,S,run,?_⟩
  intro extra
  obtain ⟨s,chooseBatch⟩ := chooseScales extra
  obtain ⟨C,p,v,hv,frames⟩ := eventually_selected_receipt_work.{u,v} S hm s
  have charged : AdmissibleRange v (selectedReceiptAt.{u,v} S s C p) := frames
  refine ⟨s,C,p,?_⟩
  intro E d Q A T B j H R k limit hlimit
  obtain ⟨b,cap,cell,sizes⟩ := chooseBatch E (max d p) Q A T B j H R k (min limit v) (lt_min hlimit hv)
  have nodes := charged.shrink (cap.trans (min_le_right ..))
  refine ⟨b,cap.trans (min_le_left ..),nodes,cell,?_⟩
  intro cut
  filter_upwards [sizes cut,nodes.stretched b.rho_omega.le] with n physical receipt
  exact ⟨physical.1,receipt,physical.2⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryRealizedSchedule

/-! # The full realized Boolean history on the calibrated site schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing PublicCapacity
open Diagonal TeamScales Filter EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The actual gate and guess size of the concrete calibrated machine, including
subdivision, all selected source frames, terminal motion and the repeated grid
initializer. The schedule chooses all these gate lists before the child's
field tables and before any histogram word is supplied. -/
def WithinHistoryBudget {P : Type} [Fintype P] (bits : P → ℕ) {r n start T : ℕ}
    (deep : S.floor+1+S.drop*T ≤ start) (base Q : ℕ)
    (R : Compiled bits deep (boundaryBudget S base) (innerCap S base) (60*logWidth r n)) : Prop :=
  ∀ {σ : Type} [Fintype σ]
    (f : Frame σ (Boundary.Pins S start (boundaryShape S start) (60*logWidth r n) 0)), f.size≤2 →
    ((Q*(compile R.machine.steps T le_rfl (repeatLeaf (fan S) f T)).size+
      Fintype.card (Slot (fan S) (Machine.Guess S start (fun _ _ => 60*logWidth r n)) T) : ℕ) : ℝ) <
      r*(n:ℝ)^(92/100:ℝ)

set_option maxHeartbeats 1100000 in
/-- Every sufficiently large admissible processor obtains a concrete machine.
Its gate estimate uses the actual measured boundary and source frames supplied
by compilation, and every count pin is charged once at its own node. -/
theorem eventually_realized_sizes (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{max 1 u,u} d) (Q : ℕ) :
    ∃ A a₀ B b J j : ℕ, ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      ∀ base : ℕ, 1+base ≤ TeamScales.width n (1/2:ℝ) → ∀ (P : Type) [Fintype P] (bits : P → ℕ),
        let T := epochs scales.τ n
        let start := CoverScale.initialDepth (Cube D) r n
        ∃ deep : S.floor+1+S.drop*T ≤ start,
        ∃ R : Compiled bits deep (boundaryBudget S base) (innerCap S base) (60*logWidth r n),
          Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j R.machine ∧
          WithinHistoryBudget S (n:=n) (r:=r) bits deep base Q R := by
  obtain ⟨A,a₀,B,b,J,j,source⟩ := eventually_compiled S hm scales physical
  obtain ⟨ω,hω,work⟩ := Machine.eventually_machine_history S A a₀ B b J j Q scales
  refine ⟨A,a₀,B,b,J,j,ω,hω,?_⟩
  filter_upwards [source,work] with n comp bound
  intro r hr room base small P fp bits T start
  obtain ⟨deep,R,raw⟩ := comp r hr base small P bits
  refine ⟨deep,R,?_⟩
  let w := 60*logWidth r n
  have localSize : Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j R.machine := by
    constructor
    · exact fun t ht => (raw t ht).1
    · exact fun t ht => (raw t ht).2.1
    · intro t ht i hi
      exact (Nat.le_add_right _ _).trans ((raw t ht).2.2 ⟨i,hi⟩)
    · intro t ht i hi
      let z : Fin S.rounds := ⟨i,hi⟩
      have pins := (Fintype.card_congr (Physical.pinEquiv (I := Cube D) (e := e)
        (B := fun i => (S.source.pattern i).bins.Bin) (depth := S.level (offset S start t))
        (fun _ => w) z)).symm
      exact pins.le.trans ((Nat.le_add_left _ _).trans ((raw t ht).2.2 z))
  refine ⟨localSize,?_⟩
  intro σ inst f hf
  exact bound r hr room deep P bits (Boundary.Pins S start (boundaryShape S start) w)
    (fun t => S.source.StatePins S.last (S.high (offset S start t))
      (fun j => (before S start t j).sites) (fun j => (before S start t j).edges) w)
    (Boundary.Good (S:=S) (start:=start) (shape:=boundaryShape S start) (bits:=bits) (w:=w) (boundaryBudget S base))
    R.machine localSize f hf

set_option maxHeartbeats 1100000 in
/-- The calibrated compiler realizes the full physical histogram circuit at every sufficiently large processor length. -/
theorem eventually_realized_history (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{max 1 u,u} d) (Q : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      ∀ base : ℕ, 1+base ≤ TeamScales.width n (1/2:ℝ) → ∀ (P : Type) [Fintype P] (bits : P → ℕ),
        let T := epochs scales.τ n
        let start := CoverScale.initialDepth (Cube D) r n
        ∃ deep : S.floor+1+S.drop*T ≤ start,
        ∃ R : Compiled bits deep (boundaryBudget S base) (innerCap S base) (60*logWidth r n),
          WithinHistoryBudget S (n:=n) (r:=r) bits deep base Q R := by
  obtain ⟨A,a₀,B,b,J,j,ω,hω,haveR⟩ := eventually_realized_sizes S hm scales physical Q
  refine ⟨ω,hω,?_⟩
  filter_upwards [haveR] with n result
  intro r hr room base small P fp bits T start
  obtain ⟨deep,R,_,bound⟩ := result r hr room base small P bits
  exact ⟨deep,R,bound⟩

/-- A concrete calibrated schedule exists before the epoch parameters, batch
length, processor count and all input/output fields. At every sufficiently
large admissible size its actual enriched history meets the strict rate. -/
theorem exists_realized_schedule (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ S : SiteSchedule e, ∀ {a x : ℕ} (scales : EpochScales S a x) (Q : ℕ),
      ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
        ∀ base : ℕ, 1+base ≤ TeamScales.width n (1/2:ℝ) → ∀ (P : Type) [Fintype P] (bits : P → ℕ),
          let T := epochs scales.τ n
          let start := CoverScale.initialDepth (Cube D) r n
          ∃ deep : S.floor+1+S.drop*T ≤ start,
          ∃ R : Compiled bits deep (boundaryBudget S base) (innerCap S base) (60*logWidth r n),
            WithinHistoryBudget S (n:=n) (r:=r) bits deep base Q R := by
  obtain ⟨S,physical⟩ := exists_enriched_executions.{max 1 u,u} e hm
  exact ⟨S,fun scales Q => eventually_realized_history S hm scales physical Q⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSelectedPrivateFieldRows

/-! # Coherent private field rows on the selected machine at every outer level

The repeated flattening of the public inner copy-and-port rectangle defines
the outer port numbering. Each active selected compilation supplies the
actual subdivision, stage and terminal sparse cable rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing Inherited PublicCapacity EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Public outer port capacity, growing by precisely the inner copy fan at each level. -/
def portCapacity (base : ℕ) : ℕ → ℕ
  | 0 => base
  | t+1 => Parallel.nestedCapacity S.fanIn (portCapacity base t) S.rounds

/-- Public outer ports obtained by flattening the genuine nested-copy names. -/
def privatePorts {P : Type} {np : ℕ} (leaf : P ↪ Fin np) :
    (t : ℕ) → Port (fan S) P t ↪ Fin (portCapacity S np t)
  | 0 => leaf
  | t+1 => Flat.portRows S.rounds (Parallel.nestedPorts S.fanIn (privatePorts leaf t) S.rounds)

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {w np : ℕ} (C : Compiled bits deep budget cap w) (leaf : P ↪ Fin np)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)

/-- The actual site/cable/port metadata used by the complete selected machine's private tapes. -/
noncomputable def Compiled.privateSiteRows (t : ℕ) (ht : t<T) : (C.machine t ht).F.SiteRows :=
  (C.atLevel t ht).program.privateSiteRows (privatePorts S leaf t) (seeds t)

/-- No cable or port naming hypothesis is required of the selected physical machine. -/
noncomputable def Compiled.privateFieldRows (t : ℕ) (ht : t<T) :
    (C.machine t ht).FieldRows (C.privateSiteRows leaf seeds t ht) (privatePorts S leaf t) (privatePorts S leaf (t+1)) :=
  (C.atLevel t ht).fieldRows (privatePorts S leaf t) (seeds t)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenHookSection

/-! # Executable terminal-hook section on a sewn successor

A single physical tile capacity and a bound on the predecessor's bin populations
cover every immutable profile prefix and clipped hook address, even for empty
clipped bands. The compiled tape contributes its exact hook suffix at terminals
and the empty list at all other successor sites.
-/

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

/-- Actual terminal hook suffix of a sewn site, empty at each other site kind. -/
noncomputable def records (v : (G₀).Site) : List Record :=
  match v with
  | .inr ⟨a,.inr (.inl t)⟩ => InheritedProfile.hookRows e p₀ b₀ perm or₀ first q a sID eID portID
      (fun a => (binCode a).val) t
  | _ => []

/-- The numerical room shared by the main seed packet emitter and the independent
hook suffix. The latter's clipped ordinal can reach the entire original bin count. -/
noncomputable def sourceRoom (e : PaidIdentity K D m) (first : Fin D × Bool) (M B : ℕ) : ℕ :=
  BankJoint.addressCoefficient e first*(BankCharges.bound e*M+M+1)+B

omit [NeZero D] in
/-- The one public numerical bound supplies both emitter fits and unit-tag room. -/
theorem sourceRoom_fits (M B : ℕ) (hf : sourceRoom e first M B < 2^w) :
    BankJoint.addressCoefficient e first*(BankCharges.bound e*M+M+1) < 2^w ∧
      BankCharges.bound e*M+M+B < 2^w ∧ 1 < 2^w := by
  have hpos : 0 < BankJoint.addressCoefficient e first := by unfold BankJoint.addressCoefficient; omega
  have hle := Nat.le_mul_of_pos_left (BankCharges.bound e*M+M+1) hpos
  unfold sourceRoom at hf
  omega

/-- One physical receipt on the genuine saved precursor and sewn successor.
Population widths, profile histogram entries, edge occupancy and stable
addresses are all observations of the concrete input assignment. -/
structure SourceData (x : σ → Bool) (prior payload : (p₀).layout.Site → ℕ) (M B : ℕ) : Prop where
  /-- Real predecessor bin labels, occupied slots and their widths. -/
  population : PublicPopulation.Represents pop p.layout bin slot binCode x
  /-- Width of each actual old cable. -/
  widths : ∀ z,value (x ∘ pop.width (slot z)) = p.layout.width z
  /-- Simultaneous upper bound on actual old bin populations. -/
  bins : ∀ a,count p.layout bin a ≤ B
  /-- Actual successor owner, incidence and width columns. -/
  geometry : Represents G₀ cell aux sID eID portID F x
  /-- Every successor edge and only a true successor edge is enabled. -/
  enabled : ∀ k,x (occupied k) = true ↔ k ∈ Set.range eID
  /-- Both the per-seed multiplicity and each accepted histogram component. -/
  histogram : ∀ a i,value (fun k => counts.eval x (a,i,k)) = i.elim (blocks (p₀).layout b₀ perm m a) (q a).val
  /-- Expanded record capacity on each actual successor tile. -/
  capacity : ∀ c,localRecords G₀ true (Sum.elim prior (fun _ => 0))
    (Sum.elim payload (fun z => bankUses e (blocks (p₀).layout b₀ perm m z.1) (q z.1).val z.2))
    (fun v => cell v = c) ≤ M
  /-- The fixed word width covers the intrinsic profile fields and the old clipped ordinal. -/
  room : sourceRoom e first M B < 2^w

/-- The native frozen hook program defines a physical section of the whole successor
under its actual named site embedding. -/
theorem successor_section (hc : ComputesCuts (m := m) pop binCode perm cut) (x : σ → Bool)
    (prior payload : (p₀).layout.Site → ℕ) (M B : ℕ)
    (data : SourceData pop binCode perm e seed F counts occupied p slot bin positive first q oldSite portID cell aux
      x prior payload M B) :
    (schema old D w).Section ((asTape (native e seed F counts cut occupied)).eval x)
      ((sID).trans (F.sites.trans Fin.valEmbedding))
      (records binCode perm e seed p slot bin positive first q oldSite portID) := by
  obtain ⟨_,room,hone⟩ := sourceRoom_fits e first M B data.room
  have hin (v : (G₀).Site) : incoming G₀ v < 2^w := by
    have h := incoming_le_cap e p₀ b₀ perm or₀ first q cell prior payload M data.capacity v
    exact h.trans_lt (by omega)
  constructor
  · intro r _ active
    exact owners e seed F counts cut occupied p₀ b₀ perm or₀ first q oldSite old₀ portID cell aux
      data.geometry data.enabled r active
  · intro v
    change SiteShape e p₀ S at v
    rcases v with oldV | ⟨a,(_ | t | ⟨i,v⟩)⟩
    · exact at_other e seed F counts cut occupied p₀ b₀ perm or₀ first q oldSite old₀ portID cell aux
        data.geometry data.enabled (.inl oldV) (by intro _ _ h; cases h)
    · apply at_other e seed F counts cut occupied p₀ b₀ perm or₀ first q oldSite old₀ portID cell aux
        data.geometry data.enabled (.inr ⟨a,.inl ()⟩)
      intro b t h
      have he := congrArg (fun x : Σ _ : S, TemplateSite e => x.2) (Sum.inr.inj h)
      cases he
    · apply saved_at_terminal pop binCode perm cut e seed F counts occupied p slot bin positive first q oldSite portID cell aux
        hc x data.population (fun b => (data.bins b).trans_lt (by omega)) data.widths data.geometry hin data.enabled
        a t hone (data.histogram a none)
      intro z
      let src := decide (or₀ z.val = t.2)
      let side := if src then or₀ z.val else !(or₀ z.val)
      have hd := (hook_fields e p₀ b₀ perm or₀ first q (fun a => (binCode a).val) a t.1 z src).2.1
      have hi := seed_slab_le e p₀ b₀ perm or₀ first q cell prior payload M data.capacity a (.inr (.inl (t.1,side)))
      have hc' : count (p₀).layout b₀ (perm t.1 a) ≤ B :=
        (CutCircuit.dense_count p.layout slot bin (perm t.1 a)).le.trans (data.bins _)
      rw [hd]
      exact (Nat.add_le_add hi hc').trans_lt room
    · apply at_other e seed F counts cut occupied p₀ b₀ perm or₀ first q oldSite old₀ portID cell aux
        data.geometry data.enabled (.inr ⟨a,.inr (.inr ⟨i,v⟩)⟩)
      intro b t h
      have he := congrArg (fun x : Σ _ : S, TemplateSite e => x.2) (Sum.inr.inj h)
      cases Sum.inr.inj he

end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkSchedule

/-! # The work kernel on the scheduled successor rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicEndpoints
open Epoch Epoch.Round Cover PackedHistoryCircuit PackedHistoryCircuit.Normalized InheritedBank
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {D m k V V' E n np w : ℕ} [NeZero D] {K : Type} [Field K]
variable (e : PaidIdentity K D m) {A B Old : Type} [Fintype A] [Fintype B] [Fintype Old]
variable (seed : A ↪ Fin n) (p : Ports np) (eq : V' = siteCapacity e (k*V) n) (fit : V' ≤ 2^w)
variable (geom : Frame ((Fin k × Old) ⊕ (A × Fin e.count × Fin w)) (SavedPins B V' E w ⊕ Unit))

/-- Compile the literal selected stage on its prescribed source-path
rectangle, retaining both site-width words in its output. -/
noncomputable def jointAt : Frame (WidthInput Old A k V e.count w) (WithWidths (SavedPins B V' E w) V' w ⊕ Unit) := by
  subst V'
  exact jointNode (k := k) (V := V) (E := E) (w := w) (B := B) (Old := Old) e seed (p.parallel k V).host (p.parallel k V).width fit geom

variable {d lev : ℕ} {Bin P : Type} [Fintype Bin] [Fintype P] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K (Cube D) d}
variable (s : Stage m Bin lev child) (q : s.Index e) (old : ∀ i, Site.Programs (child i).pack.layout)
variable (names : ∀ i, (child i).pack.layout.Site ↪ Fin V) (pdir : Directory (s.result e q) V' E)
local notation3 "Seeds" => ((Cube D → Deck (lev+1)) × Bin)
variable (code : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n) (port : P ↪ Fin np)
variable (binName : ((Cube D → Deck (lev+1)) × Bin) → ℕ) (position : e.Entry → ℕ)
local notation3 "next" => s.privatePrograms e q old pdir.sites pdir.cables (Parallel.portRows k port) binName position
local notation3 "saved" => ((s.result e q).dense pdir.cables).pack.layout
variable (kernel : Frame ((Fin k × Old) ⊕ (((Cube D → Deck (lev+1)) × Bin) × Fin e.count × Fin w)) (SavedPins B V' E w ⊕ Unit))
variable (y : Fin k → WithWidths Old V w → Bool) (room : ∀ t, s.matched t < 2^w)
local notation3 (prettyPrint := false) "guess" => NamedReceipt.word s room q
local notation3 (prettyPrint := false) "x" => Sum.elim (fun z : Fin k × WithWidths Old V w => y z.1 z.2) guess
local notation3 (prettyPrint := false) "prior" => Sum.elim (fun z : Fin k × Old => y z.1 (.inl z.2)) guess
local notation3 (prettyPrint := false) "f" => jointAt (k := k) (V := V) (V' := V') (w := w) (E := E) (B := B) (Old := Old) e code p eq fit kernel

/-- The actual branch in the scheduler's rectangle has the evaluated
geometry and exact numeric fields of its complete installed programs. -/
theorem jointAt_image (site : pdir.sites.trans (finCongr eq).toEmbedding = siteRows e s.input (parallelName names) code)
    (input : ∀ i, Covers (names i) (fun v => (old i v).program.size) (assignedColumn true) (y i))
    (ready : PublicEndpoints.Represents saved pdir.dense.sites pdir.dense.cables pdir.dummy
      (fun z => kernel.eval prior (.inl (.inr (.inr z)))))
    (ports : ∀ i, p.Reads (child i).pack.layout (names i) port)
    (width : ∀ i, p.width i < 2^w) (holes : ∀ i ∉ Set.range port, p.width i = 0)
    (data : ∀ i, RecordData (child i).pack.layout) {C T : ℕ} (hT : 0<T) (cert : s.RecordFactor e C)
    (cap : ∀ i, RecordsWithin (child i) (data i) true T)
    (charge : ∀ i v, (old i v).program.publicNodes ≤ (data i).prior v ∧ (old i v).program.expandedLoad ≤ (data i).payload v)
    (word : 2*(loadMultiplier e*C*k*T) < 2^w) :
    ((fun z => (f).eval x (.inl (.inl z))) = kernel.eval prior ∘ Sum.inl) ∧
      ∀ b, Covers pdir.dense.sites (fun v => if b then (next v).program.size else (next v).program.work)
        (assignedColumn b) ((f).eval x ∘ Sum.inl) := by
  subst V'
  exact joint_image e s q old names pdir code p port binName position fit kernel y room site input ready ports width holes
    data hT cert cap charge word

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end
