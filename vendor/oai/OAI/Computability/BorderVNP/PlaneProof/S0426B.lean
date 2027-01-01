module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0236
public import OAI.Computability.BorderVNP.PlaneProof.S0420
public import OAI.Computability.BorderVNP.PlaneProof.S0420B
public import OAI.Computability.BorderVNP.PlaneProof.S0413B
public import OAI.Computability.BorderVNP.PlaneProof.S0406B
public import OAI.Computability.BorderVNP.PlaneProof.S0384
public import OAI.Computability.BorderVNP.PlaneProof.S0407
public import OAI.Computability.BorderVNP.PlaneProof.S0342
public import OAI.Computability.BorderVNP.PlaneProof.S0385

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalChosenTallyCapacity

/-! # All numerical inputs of the native residue reader on the selected schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized Branch ResidueIndex ResidueBox
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BigOperators

universe u

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ}

/-- Exact field widths required by the residue reader at one calibrated
length. The data are uniform over every subsequent matrix and path choice. -/
def ReaderTallyInputsAt {K : Type*} [Field K] (cube : FixedCube K)
    {scales : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{u} scales (E+1) d Q A B j) (n : ℕ) : Prop :=
    ∀ k : ℕ, n = k+1 →
      let r := stretch b.ρ n
      let size := stretch b.σ n
      let R := b.physical.teamsPred n+1
      let h := pairedTableParameters (k+1) size
      let ξ := (scales.τ:ℝ)/5
      let symbols := Cube.alphabet scales.α n
      ∀ W : ℝ, W ≤ (R*exterior ξ r n : ℕ) →
      let blocks := blocksFor W (cube.h*cube.b) (symbols^(cube.pred+1))
      ∀ (Gadget : Type) (deg : ℕ)
        (t : Tally (Fin R) (Fin h) Gadget (Nat.clog 2 (r*(2*k+1)+1)))
        (payload : ℕ), payload ≤ (r*n+1)^2 →
        (∀ g, (∑ team, t.counts team g) ≤ payload + Fintype.card (Packet cube.pred symbols blocks × Vertex (cube.pred+1))) →
        Fits (radius (batchDegree R h r k) deg) (parameterShift t.exponents) ∧
        (∀ i, t.exponents i < 2^b.physical.tally n) ∧
        (∀ g, (∑ team, t.counts team g) < 2^b.physical.multBits n) ∧
        (∀ g, (∑ team, t.counts team g) < 2^b.physical.tally n)

/-- All parameter powers and scalar multiplicities on one complete assigned row
fit the actual chart and machine fields. The threshold precedes the field chart,
history, payload, pin, and the matrix reader. The measured host and packet counts
refer to this row's own terminal layout. -/
theorem JointSchedule.eventually_reader_tally_inputs {K : Type*} [Field K] (cube : FixedCube K)
    {scales : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{u} scales (E+1) d Q A B j) :
    ∀ᶠ n : ℕ in atTop, ReaderTallyInputsAt cube b n := by
  filter_upwards [b.eventually_lengths 0,b.eventually_word_capacity 288 7,
    b.eventually_payload_packet_capacity cube 1 2,eventually_ge_atTop 1] with n length words capacity hn
  intro k eqn
  subst n
  intro r size R h ξ symbols W occupied blocks Gadget deg t payload measured multiplicities
  have hr := stretch_one b.ρ (k+1)
  have nn : k+1 ≤ r*(k+1)+1 := (Nat.le_mul_of_pos_left _ hr).trans (Nat.le_succ _)
  have sizeLe : size ≤ r := by
    have bound := length.replication
    have power := Nat.le_self_pow (by decide : (24:ℕ) ≠ 0) (k+1+size+2)
    exact (show size ≤ k+1+size+2 by omega).trans (power.trans bound)
  have teams : R ≤ k+1 := by
    have exp : 2*(scales.α:ℝ) ≤ 1 := by linarith only [scales.alpha_small]
    have one : 1 ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast hn
    have tight := length.teams.2.trans (Real.rpow_le_rpow_of_exponent_le one exp)
    rw [Real.rpow_one] at tight
    exact_mod_cast tight
  have hs : size ≤ r*(k+1)+1 := sizeLe.trans ((Nat.le_mul_of_pos_right _ hn).trans (Nat.le_succ _))
  have cap (g : Gadget) := capacity W occupied payload (∑ team, t.counts team g)
    (by simpa only [one_mul] using measured) (multiplicities g)
  exact ⟨t.assigned_shift deg,t.assigned_power_lt hr (teams.trans nn) hs words.2.2.2.1,
    fun g => (cap g).2.2.2,fun g => (cap g).2.2.1⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistorySeedPlan

/-! # The complete geometric history on the actual repeated private grid -/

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

/-- The realized geometry circuit uses the actual grouped seed port type,
real channel width and immutable tape length on the chosen bottom cover. -/
structure SeedPlan (n r d T copies headerFactor Q : ℕ) where
  /-- Every selected epoch is above the preparation cutoff. -/
  deep : S.floor+1+S.drop*T ≤ d+1
  /-- Concrete compiled sparse histories for the repeated physical grouped grid. -/
  compiled : Compiled (fun _ : Fin (GridHosts.tileCount axes d) => copies*GridHosts.inputBlockWidth r n axes d) deep
    (boundaryBudget S (initialMass (D:=D) n r d copies headerFactor))
    (innerCap S (initialMass (D:=D) n r d copies headerFactor)) (60*logWidth r n)
  /-- Exact initial grid identifiers fit in the common processor word. -/
  fits : GridHosts.tileCount axes d ≤ 2^(60*logWidth r n)
  /-- Every repeated channel width fits in that word. -/
  small : copies*DeckGrid.seedChannelWidth n r axes d < 2^(60*logWidth r n)
  /-- The complete concrete gate list and literal profile bits fit the execution budget. -/
  within : WithinHistoryBudget S (r:=r) (n:=n) _ deep (initialMass (D:=D) n r d copies headerFactor) Q compiled

/-- All geometry programs and their word fits are realized on the true bottom
grid at the selected cover depth. The global seed budget follows from the
publicly padded one-copy tape and physical channel lengths on that grid. -/
theorem eventually_measured_seed (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{max 1 u,u} d)
    (headerFactor Q : ℕ) :
    ∃ A a₀ B b J j : ℕ, ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      ∃ plan : SeedPlan S n r (CoverScale.initialDepth (Cube D) r n-1) (epochs scales.τ n)
        (TeamScales.width n scales.α) headerFactor Q,
          Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j plan.compiled.machine := by
  obtain ⟨A,a₀,B,b,J,j,u,hu,realized⟩ := eventually_realized_sizes S hm scales physical Q
  obtain ⟨v,hv,words⟩ := eventually_initial_words S scales headerFactor
  refine ⟨A,a₀,B,b,J,j,min u v,lt_min hu hv,?_⟩
  filter_upwards [realized,words,eventually_ge_atTop 1] with n haveR fit hn
  intro r hr room
  let start := CoverScale.initialDepth (Cube D) r n
  let d := start-1
  let T := epochs scales.τ n
  let copies := TeamScales.width n scales.α
  let base := initialMass (D:=D) n r d copies headerFactor
  have depth_eq : d+1=start := by
    have hs : 1 ≤ start := Nat.succ_pos _
    dsimp only [d]; omega
  have stretch (i : ℝ) (hi : min u v ≤ i) : (r:ℝ)≤2^((n:ℝ)^i) :=
    room.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1≤(n:ℝ)) hi))
  obtain ⟨hbase,tiles,edges⟩ := fit r hr (stretch v (min_le_right ..))
  let bits := fun _ : Fin (GridHosts.tileCount axes d) => copies*GridHosts.inputBlockWidth r n axes d
  obtain ⟨deep,R,localSize,budget⟩ := haveR r hr (stretch u (min_le_left ..)) base hbase _ bits
  have machine : ∃ h : S.floor+1+S.drop*T ≤ d+1,
      ∃ C : Compiled bits h (boundaryBudget S base) (innerCap S base) (60*logWidth r n),
        Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j C.machine ∧ WithinHistoryBudget S (r:=r) (n:=n) bits h base Q C := by
    rw [depth_eq]
    exact ⟨deep,R,localSize,budget⟩
  obtain ⟨h,C,localC,hC⟩ := machine
  exact ⟨⟨h,C,tiles,edges,hC⟩,localC⟩

/-- All geometry programs and their word fits are realized on the true bottom
grid at the selected cover depth. The global seed budget follows from the
publicly padded one-copy tape and physical channel lengths on that grid. -/
theorem eventually_seed_plan (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{max 1 u,u} d)
    (headerFactor Q : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      Nonempty (SeedPlan S n r (CoverScale.initialDepth (Cube D) r n-1) (epochs scales.τ n)
        (TeamScales.width n scales.α) headerFactor Q) := by
  obtain ⟨A,a₀,B,b,J,j,ω,hω,run⟩ := eventually_measured_seed S hm scales physical headerFactor Q
  refine ⟨ω,hω,?_⟩
  filter_upwards [run] with n h
  intro r hr room
  obtain ⟨plan,_⟩ := h r hr room
  exact ⟨plan⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedNamedPortHeaders

/-! # Grouped exterior-port headers in the named replay

The private program uses the nested public port injection at each combining
stage. Its numerical header is the work-width compiler's static port path.
The formulas below connect the exact same public names to the original
port row and the successive site-rectangle offsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Shortening.Adaptive Diagonal.ExternalSew.RowTrace
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open scoped Classical

variable {P : Type} {np : ℕ} (p : Ports np) (leaf : P ↪ Fin np) (k : ℕ) (V : ℕ → ℕ)

/-- The stage's grouped headers indexed by the very same copy-and-port
rectangle used to replay the persistent site programs. -/
def Ports.nested {np : ℕ} (p : Ports np) (k : ℕ) (V : ℕ → ℕ) : (j : ℕ) → Ports (Parallel.nestedCapacity k np j)
  | 0 => p
  | j+1 => (p.nested k V j).parallel k (V j)

/-- The work compiler and the private tape emitter enumerate identical slots. -/
theorem Ports.nested_table (j : ℕ) :
    (PortTable.mk np leaf p).path k V j =
      ⟨Parallel.nestedCapacity k np j,Parallel.nestedPorts k leaf j,p.nested k V j⟩ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [PortTable.path,ih]; rfl

/-- One actual attachment pointer, expressed solely in terms of its original
group and the rectangle displacements along its copy address. -/
theorem Ports.nested_host (j : ℕ) (z : Port k P j) :
    (p.nested k V j).host (Parallel.nestedPorts k leaf j z) =
      flatOffset (fun i a => a.val*V i) j (portEquiv k P j z).1 + p.host (leaf (portEquiv k P j z).2) := by
  induction j with
  | zero => exact (Nat.zero_add _).symm
  | succ j ih =>
    rcases z with ⟨a,z⟩
    have pair := finProdFinEquiv.symm_apply_apply (a,Parallel.nestedPorts k leaf j z)
    rw [portEquiv_succ,flatOffset_succ]
    change (finProdFinEquiv.symm (finProdFinEquiv (a,Parallel.nestedPorts k leaf j z))).1.val * V j +
      (p.nested k V j).host (finProdFinEquiv.symm (finProdFinEquiv (a,Parallel.nestedPorts k leaf j z))).2 = _
    rw [pair,ih,Nat.add_assoc]

/-- The occupied port widths, hole widths and width-word fits all propagate
through a path of the actual nested private-program rows. -/
theorem Ports.nested_widths {bits : P → ℕ} {w : ℕ}
    (small : (PortTable.mk np leaf p).Widths bits w) (j : ℕ) :
    (PortTable.mk _ (Parallel.nestedPorts k leaf j) (p.nested k V j)).Widths (Shortening.Adaptive.width bits k j) w := by
  rw [← p.nested_table leaf k V]
  exact small.path k V j

/-- There is one header per grouped argument slot in each leaf. -/
theorem nested_count (k np j : ℕ) : Parallel.nestedCapacity k np j = k^j*np := by
  induction j with
  | zero => simp [Parallel.nestedCapacity]
  | succ j ih => rw [Parallel.nestedCapacity,ih,pow_succ]; ac_rfl

open Crossing Epoch Epoch.Round Cover Packing
open scoped BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
variable (S : SiteSchedule e) (start : ℕ)

/-- Grouped port header on the public boundary of each outer epoch. The
terminal flattening relabels ports, retaining their compiled numerical slots. -/
noncomputable def Ports.outer {np : ℕ} (p : Ports np) (S : SiteSchedule e) (start : ℕ) : (t : ℕ) → Ports (SelectedSchedule.portCapacity S np t)
  | 0 => p
  | t+1 => (p.outer S start t).nested S.fanIn (fun j => (SelectedSchedule.before S start t j).sites) S.rounds

/-- Physical row of an original argument at the outer boundary. -/
theorem Ports.outer_host (t : ℕ) (z : Port (fan S) P t) :
    (p.outer S start t).host (SelectedSchedule.privatePorts S leaf t z) =
      flatOffset (compiledOffset S start) t (portEquiv (fan S) P t z).1 +
        p.host (leaf (portEquiv (fan S) P t z).2) := by
  induction t with
  | zero => exact (Nat.zero_add _).symm
  | succ t ih =>
    rcases z with ⟨i,z⟩
    let pr := SelectedSchedule.privatePorts S leaf t
    let a := (portEquiv S.fanIn (Port (fan S) P t) S.rounds).symm (i,z)
    have ha := (portEquiv S.fanIn (Port (fan S) P t) S.rounds).apply_symm_apply (i,z)
    have h := (p.outer S start t).nested_host pr S.fanIn
      (fun j => (SelectedSchedule.before S start t j).sites) S.rounds a
    rw [show portEquiv S.fanIn (Port (fan S) P t) S.rounds a = (i,z) from ha] at h
    rw [portEquiv_succ,flatOffset_succ]
    exact h.trans ((congrArg (compiledOffset S start t i + ·) (ih z)).trans (Nat.add_assoc ..).symm)

/-- Complete width receipt at every outer boundary. -/
theorem Ports.outer_widths {bits : P → ℕ} {w : ℕ}
    (small : (PortTable.mk np leaf p).Widths bits w) (t : ℕ) :
    (PortTable.mk _ (SelectedSchedule.privatePorts S leaf t) (p.outer S start t)).Widths (Shortening.Adaptive.width bits (fan S) t) w := by
  induction t with
  | zero => exact small
  | succ t ih =>
    exact ((p.outer S start t).nested_widths (SelectedSchedule.privatePorts S leaf t) S.fanIn
      (fun j => (SelectedSchedule.before S start t j).sites) ih S.rounds).flatten

/-- Count grouped headers in an entire outer tree and an additional partial inner tree. -/
theorem path_count (t j : ℕ) :
    Parallel.nestedCapacity S.fanIn (SelectedSchedule.portCapacity S np t) j = S.fanIn^j * ((fan S)^t*np) := by
  have total (u : ℕ) : SelectedSchedule.portCapacity S np u = (fan S)^u*np := by
    induction u with
    | zero => simp [SelectedSchedule.portCapacity]
    | succ u ih => rw [SelectedSchedule.portCapacity,nested_count,ih,pow_succ]; dsimp only [fan]; ac_rfl
  rw [nested_count,total]

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNodeProgram

/-! # Shared-input record emitter of one selected shortening node

The predecessor array, clipped band fields, current count array and next cable
directory all occur as fixed wire names. The new layer, seed checks and hook
suffix are generated by their actual gate lists on that same assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Node

open CellSparse Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open DirectoryCircuit InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m n s old np C C' d d' k k' w binBits : ℕ} [NeZero D] {K : Type*} [Field K]
variable (e : PaidIdentity K D m) (first : Fin D × Bool) (hm : 0 < m)
variable {A : Type} [Fintype A] (seed : A ↪ Fin n)
variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (S : Schema R B)
variable (carried : Frame σ (Pins R B d'))
variable (oldF : Fields s old np C d k w σ)
variable (newF : Fields (siteCapacity e s n) (edgeCapacity e old n) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (counts : Frame σ (A × Option (Fin e.count) × Fin w))
variable (work extent : Fin s → Fin w → σ) (occupied : Fin old → σ) (ports : Fin np → Bool)
variable (successor : Fin (edgeCapacity e old n) → σ)

private noncomputable def layer := (LayerRows.exists_successor_layer.{_,_,0} e oldF newF cut work extent occupied ports successor).choose
private noncomputable def birth := (Birth.exists_mainSection e first seed newF counts hm).choose
private noncomputable def hook := HookTape.asTape (InheritedHook.native e seed newF counts cut successor)

local notation3 "lf" => layer e oldF newF cut work extent occupied ports successor
local notation3 "bf" => birth e first hm seed newF counts
local notation3 "hf" => hook e seed newF cut counts successor

/-- The actual four-way chronological node frame, with the selected three physical
writers fixed before any represented input network or histogram is specified. -/
noncomputable def frame := nodeFrame carried lf bf hf

/-- The carried and the three newly emitted public row rectangles. -/
noncomputable def schema (old np w : ℕ) := nodeSchema S (LayerRows.schema old D np w) (Birth.schema e first A w)
  (HookTape.schema old D w)

/-- Complete size bound of the uniform node emitter, charging every actual gate list. -/
theorem frame_size : (frame e first hm seed carried oldF newF cut counts work extent occupied ports successor).size ≤
    carried.size +
      ((LayerRows.budget e oldF newF cut work extent + lookupCost s (Fintype.card (Layer.Row old D np)) d d') +
      ((Fintype.card (Birth.Row e first A)*(1+d') + (counts.size+(Views.frame newF).size+6+
          Fintype.card A*((InheritedProfile.adjustNodes e + BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e +
            BankJoint.nodes e first)*(100*(w+1)^2)))) +
        (counts.size+PackedDeckScore.queryCost (PackedDeckScore.batchBits (A × (Fin D × Bool)) (InheritedHook.Row old D)) d' w+
         cut.size+(Views.frame newF).size+1+Fintype.card (InheritedHook.Row old D)*(InheritedHook.nodes e*(100*(w+1)^2))))) := by
  simp only [frame,nodeFrame_size]
  have hl := (LayerRows.exists_successor_layer.{_,_,0} e oldF newF cut work extent occupied ports successor).choose_spec.1
  have hb := (Birth.exists_mainSection e first seed newF counts hm).choose_spec.1
  have hh := InheritedHook.native_size e seed newF counts cut successor
  rw [show (hf).size = (InheritedHook.native e seed newF counts cut successor).size from rfl]
  exact Nat.add_le_add_left (Nat.add_le_add hl (Nat.add_le_add hb hh)) _

variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (code : A ↪ Fin (2^binBits))
variable (perm : Fin D → Equiv.Perm A) (cuts : InheritedHook.ComputesCuts (m := m) pop code perm cut)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option A) (positive : p.layout.Edge → Bool)
variable (q : Counts e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm)
variable (siteID : p.layout.Site ↪ Fin s) (portID : P ↪ Fin np) (states : p.layout.Site → Site)
variable (prior payload : p.layout.Site → ℕ) (position : e.Entry → ℕ)

private noncomputable abbrev packed := densePack p slot
private noncomputable abbrev labels := CutCircuit.denseBin p.layout slot bin
private noncomputable abbrev orient := positive ∘ (Names.denseSlot p.layout slot).symm
private noncomputable abbrev G := (output e (packed p slot) (labels p slot bin) perm (orient p slot positive) first q).layout
variable (cell : (G e first perm p slot bin positive q).Site → Fin C') (aux : (G e first perm p slot bin positive q).Site → ℕ)
local notation3 "p₀" => packed p slot
local notation3 "bin₀" => labels p slot bin
local notation3 "or₀" => orient p slot positive
local notation3 "oldID" => CutCircuit.denseRows p.layout slot
local notation3 "sID" => siteRows e p₀ siteID seed
local notation3 "eID" => outputRows e p₀ bin₀ perm or₀ first q oldID seed
local notation3 "name₀" => (fun a => (code a).val)
local notation3 "key" => (sID).trans (newF.sites.trans Fin.valEmbedding)
local notation3 "pieces" name => (fun v => Layer.orderedCuts p₀ oldID portID v e bin₀ perm name or₀ first q eID)

include cuts in
set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exact ordered tape installed by this frame at every physical site of the selected
successor. The three fresh sections follow from true geometry, old populations, accepted
counts and measured cell loads. -/
theorem image (x : σ → Bool) (M U : ℕ)
    (h : HookTape.SourceData pop code perm e seed newF counts successor p slot bin positive first q siteID portID cell aux
      x prior payload M U)
    (hc : S.Section (carried.eval x) key (carriedRows e p₀ states))
    (previous : Views.EndpointData p.layout oldF siteID slot portID x)
    (hw : ∀ v, value (x ∘ work (siteID v)) = (states v).work)
    (he : ∀ v, value (x ∘ extent (siteID v)) = (states v).size)
    (hin : ∀ v, (states v).incoming = incoming p.layout v)
    (payloads : ∀ v, (states v).work ≤ payload v)
    (tileCap : ∀ t, localRecords (G e first perm p slot bin positive q) true
      (nextPrior e p₀ bin₀ perm or₀ first q prior) (nextPayload e p₀ bin₀ perm or₀ first q payload)
      (fun v => cell v = t) < 2^w)
    (used : ∀ i,x (occupied i) = true ↔ i ∈ Set.range oldID) (hp : ∀ i,ports i = true ↔ i ∈ Set.range portID)
    (name : A → ℕ := name₀) :
    (schema e first (A := A) S old np w).Image
      ((frame e first hm seed carried oldF newF cut counts work extent occupied ports successor).eval x) key
      (roundSites e p₀ bin₀ perm or₀ first q name position sID eID portID states (pieces name)) := by
  have hU : U < 2^w := (Nat.le_add_left _ _).trans_lt h.room
  have hr := LayerRows.saved_inputs e oldF newF cut work extent successor p slot bin perm positive first q siteID portID
    seed states prior payload pop code cuts name x h.population (fun a => (h.bins a).trans_lt hU) h.widths previous
    (Views.EndpointData.of_rep _ _ _ _ _ h.geometry) hw he h.enabled hin payloads cell tileCap
  have hl := (LayerRows.exists_successor_layer.{_,_,0} e oldF newF cut work extent occupied ports successor).choose_spec.2
    p₀ bin₀ perm name or₀ first q siteID oldID portID seed states prior payload x hr used hp
  have layerOk := LayerRows.successor_section e newF p₀ siteID seed ((lf).eval x)
    (fun v => ((pieces name) v).map (Slice.record (states v))) (by simpa only [layer,List.map_map,Function.comp_def] using hl)
  have birthOk := (Birth.exists_mainSection e first seed newF counts hm).choose_spec.2
    p₀ bin₀ perm or₀ q siteID oldID portID cell aux x h.geometry h.histogram prior payload M h.capacity
    (HookTape.sourceRoom_fits e first M U h.room).1
  have hookOk := HookTape.successor_section pop code perm cut e seed newF counts successor p slot bin positive first q
    siteID portID cell aux cuts x prior payload M U h
  have records : HookTape.records code perm e seed p slot bin positive first q siteID portID =
      terminalRows e p₀ bin₀ perm or₀ first q name sID eID portID := by
    funext v
    change SiteShape e p₀ A at v
    rcases v with v | ⟨a,(_ | t | ⟨i,v⟩)⟩ <;> rfl
  rw [records] at hookOk
  exact node_image_key e p₀ bin₀ perm or₀ first q name position sID eID portID states (pieces name) S
    (LayerRows.schema old D np w) (Birth.schema e first A w) (HookTape.schema old D w)
    carried lf bf hf key x hc layerOk birthOk hookOk

end Packing.Inherited.FrozenTape.Node

end BorderVNP
end Computability
end OAI

end
