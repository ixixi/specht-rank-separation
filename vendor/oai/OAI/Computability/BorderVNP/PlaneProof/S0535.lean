module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0528
public import OAI.Computability.BorderVNP.PlaneProof.S0246
public import OAI.Computability.BorderVNP.PlaneProof.S0512
public import OAI.Computability.BorderVNP.PlaneProof.S0468B
public import OAI.Computability.BorderVNP.PlaneProof.S0496
public import OAI.Computability.BorderVNP.PlaneProof.S0479B
public import OAI.Computability.BorderVNP.PlaneProof.S0487B
public import OAI.Computability.BorderVNP.PlaneProof.S0501
public import OAI.Computability.BorderVNP.PlaneProof.S0486

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalHonestDeclarationBudget

/-! # Admission of the true cube declaration before its native execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical VPVNP VPVNP.MotifBase TeamScales Filter
open scoped BigOperators
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0224 (range_sum)

variable {l : Layout} {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups}
    {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
    {recv : A → Fin l.cells} {w : A → ℕ}

/-- The pure row declaration satisfies both integer guards as soon as the
total cost and each individual symbol obey the paper's balancing estimates. -/
theorem declarationCapacity_of_cost {X R : ℕ}
    (total : (∑ u, jointCost blocks b K h D label recv w u) ≤ ((X*(R+1) : ℕ) : ℚ)/1024)
    (maxGroup : ∀ u, jointCost blocks b K h D label recv w u ≤ (X : ℚ)/1024) :
    declarationCapacity R X blocks b K h D label recv w := by
  let weight := declarationWeight blocks b K h D label recv w
  let f := fun i => TeamNative.unscale (weight i)
  let budget : TeamBudget.Layout := ⟨R+1,X,0⟩
  have word (i : Fin l.groups) : f i.val = jointCost blocks b K h D label recv w i := by
    simp only [f,weight,declarationWeight,dite_eq_left i.isLt,TeamNative.unscale_scaledWeight,jointCost]
  have sum : (∑ i ∈ Finset.range l.groups, f i) = ∑ u, jointCost blocks b K h D label recv w u := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun i _ => word i)
  have mean : (∑ i ∈ Finset.range l.groups, f i)/((R : ℚ)+1) ≤ (X : ℚ)/1024 := by
    rw [sum]
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast at total
    linarith only [total]
  refine ⟨fun j => (budget.le_teamLimit _).mpr ?_,(budget.le_totalLimit _).mpr ?_⟩
  · have seen (v : ℚ) (hv : v ∈ (List.range l.groups).map f) : 0≤v ∧ v≤(X:ℚ)/1024 := by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
      exact ⟨by dsimp only [f,TeamNative.unscale]; positivity, (word ⟨i,List.mem_range.mp hi⟩).trans_le (maxGroup _)⟩
    have load := assigned_weight_le _ ((X:ℚ)/1024) (by positivity) seen j
    rw [range_sum] at load
    change TeamNative.unscale (TeamNative.loads R weight l.groups j) ≤ (X : ℚ)/256
    rw [congrFun (TeamNative.loads_unscale R weight l.groups) j]
    change assignGroups ((List.range l.groups).map f) (fun _ => 0) j ≤ _
    linarith only [load,mean,show (0:ℚ)≤X by positivity]
  · have additive : TeamNative.unscale (∑ i ∈ Finset.range l.groups, weight i) = ∑ i ∈ Finset.range l.groups,f i := by
      simp only [f, TeamNative.unscale, Nat.cast_sum, Finset.sum_div]
    change TeamNative.unscale (∑ i ∈ Finset.range l.groups, weight i) ≤ (X:ℚ)*((R+1 : ℕ) : ℚ)/1024
    rw [additive,sum]
    exact_mod_cast total

end Cube.GroupWeights

namespace Diagonal.FixedCube

open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.GroupWeights VPVNP TeamScales Filter
open scoped BigOperators

/-- A single eventual range suffices for every selector of the fixed integer
family and every published network satisfying the group and delivery volume
estimates. Both integral capacity guards hold before a native run is chosen. -/
theorem eventually_declarationCapacity {F : Type*} [Field F] (cube : FixedCube F)
    {α ξ : ℝ} (hα : 0 < α) (hξ : ξ < α/3) (hgap : 8*α*(cube.pred+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (r R : ℕ) (l : Layout) (blocks : ℕ) (A : Type*) [Fintype A]
      (decl : LengthDeclaration cube.pred l.groups) (select : Packet cube.pred l.groups blocks → Selector cube.pred cube.copies cube.h)
      (label : Fin l.cells → Label (cube.pred+1) l.groups) (recv : A → Fin l.cells) (size : A → ℕ),
      1 ≤ r → (R+1 : ℝ) ≤ (k:ℝ)^(2*α) → l.groups=alphabet α k →
      blocks=blocksFor (exterior ξ r k*(R+1) : ℕ) (cube.h*cube.b) (l.groups^(cube.pred+1)) →
      passesLengths cube.b cube.width select decl →
      (∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits size => recv j.1) u) label ≤
        4*((exterior ξ r k*(R+1) : ℕ) : ℝ)/((l.groups^(cube.pred+1) : ℕ) : ℝ)) →
      (∑ j, size j) ≤ 3*(R+1)*r*literal α k →
      declarationCapacity R (exterior ξ r k) blocks cube.b cube.copies cube.h decl label recv size := by
  let M := cube.h*cube.width+MotifWidths.selectorBits cube.copies (Fintype.card (Edge (cube.pred+1))) cube.h+1
  have gap : 8*α*((cube.pred+1 : ℕ) : ℝ) < 1-ξ := by simpa only [Nat.cast_add,Nat.cast_one] using hgap
  filter_upwards [eventually_group_charge_room hα hξ (cube.pred+1) (cube.h*cube.b) M cube.block_pos gap,
    eventually_ge_atTop 1] with k room hk
  intro r R l blocks A _ decl select label recv size hr hR groups count pass balanced data
  obtain ⟨small,localCap,pad,dataCap⟩ := room r (R+1) hr (by omega) (by exact_mod_cast hR)
  rw [←groups] at small localCap pad
  rw [←count] at pad
  have hd : 0 < l.groups := groups ▸ Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hk) _)
  have packet : M ≤ M*(2^cube.pred*(cube.h*cube.b)) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) cube.block_pos)
  apply declarationCapacity_of_cost (l := l)
  · exact sum_jointCost_le_cut (label := label) (recv := recv) cube.width select pass (exterior ξ r k*(R+1))
      cube.tolerance cube.scale_sqrt (cube.cost _ _ hd select) (by simpa only [Nat.cast_add,Nat.cast_one] using small)
      pad (dataCap _ data)
  · exact jointCost_le_symbol_budget cube.width select pass (exterior ξ r k) R M
      (Nat.succ_pos _) hd ((Nat.le_succ _).trans packet) balanced localCap pad

end Diagonal.FixedCube

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenSignedDeployment

/-! # One installed signed site table for all exterior assignments and pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

/-- Word zero of the previous extended header carries the exterior traffic limit
that each team's integral scheduling guard actually tests. -/
def signedBudgetWords (w X : ℕ) (j : Fin 81) : Word w :=
  if j=0 then TeamTapeInputEmit.word w X else 0

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation "first" => freeStartWith physical r 32 64 rw (k+1)

/-- Install the actual original verifier, reserved gate table and seven-word demand stream.
The task's own scalar, valuation and result banks determine every reader address.
One copy of this site table serves every pin and every public profile at this length. -/
noncomputable def ChosenReader.deployedFrozenSites : SiteData R r 64 32 rw a :=
  reader.frozenSignedData physical P ordinary fit W pos sites edges ports copies bundles headerFactor
    (fun u => (places u).valuation) (fun u => (places u).entry) (fun u => (places u).totals)
    (fun u => pinned u) L t (signedBootStripe first) (fun _ => []) gap

/-- A different per-history route layout with the same fixed broadcast length gives
the same deployed site table, ordinary operands, reference positions and program. -/
theorem ChosenReader.deployedFrozenSites_header (later : Routing.WireLayout (R+1) r link) (same : L.header=later.header) :
    reader.deployedFrozenSites physical P S fit W pos sites edges ports copies bundles headerFactor L t task exteriorBudget =
    reader.deployedFrozenSites physical P S fit W pos sites edges ports copies bundles headerFactor later t task exteriorBudget := by
  unfold ChosenReader.deployedFrozenSites
  cases L
  cases later
  cases same
  rfl

/-- With all three real overlays the transmitted extended frame is the signed
routing publisher's own full array, including the descriptor, count and cube fields. -/
theorem ChosenReader.deployedFrozenSites_fields (u : Fin (R+1)) :
    let off := (A₀).literal/4
    let ell := GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
    let raw := SignedTaskArena.rawAddress A₀ task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
    Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell =
      signedProfileExtension task (signedBudgetWords rw exteriorBudget) dir origin task.cube.cables task.cube.cells raw u.val rw
        fresh reserve (Table.size t) o field off ell := by
  intro off ell raw
  exact signed_geometry_packet task (signedBudgetWords rw exteriorBudget) dir origin task.cube.cables task.cube.cells raw u.val rw
    fresh reserve (Table.size t) o field off ell

/-- The scheduling guard reads the chosen limit through both the signed and
routing overlays. The processor can represent the entire exterior budget. -/
theorem signedBudgetWords_routed {w : ℕ} (task : SignedTaskArena.Layout) (directory : Directory.Layout)
    (raw team subtotal src cables cells X : ℕ) (fit : X<2^w) :
    (routingExtension (task.extension raw team subtotal (signedBudgetWords w X)) directory src cables cells 0).val = X := by
  change X % 2^w % 2^w = X
  rw [Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt fit]

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarPacketStartup

/-! # Length-only bound for the selected physical site’s actual unit check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdviceRate GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "n₁" => l+1
local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local notation "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
/-- The unit-mode budget of every reader address placement on the original
site table. The pin and transfer layouts use physical word counts, so the
same budget applies after the signed payload and extended registers are
installed. -/
theorem SignedCalendarAt.frozen_unit_clock :
    lengthUnitBudget (R₁+1) r₁ ℓ₁ (layout₁).header pins₁ w₁ reader.packetBitCount ≤ ticks ξ₁ r₁ (l+1) := by
  let zero := fun _ : Fin (R₁+1) => 0
  let ext := fun _ : Fin (R₁+1) => fun _ : Fin 81 => (0 : Word w₁)
  let blank := (cal.blank chart reader chargeFit).choose
  have ok := (cal.blank chart reader chargeFit).choose_spec
  have same : blank.header = (layout₁).header := ok.1.trans (cal.frozenLayout_fields chart reader chargeFit).1.symm
  rw [←same]
  have ready := (cal.sites.choose_spec chart reader chargeFit blank ok.2.1 zero zero zero ext).2.1
  exact AllocatedPacketReady.lengthClock _ _ _ _ _ _ _ ready

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenSignedInstallation

/-! # The single signed geometry and private-data installation fixed before the input pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open Shortening Shortening.Adaptive Packing.Inherited
open BorderVNP.Epoch BorderVNP.Epoch.Round
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} [NeZero D] {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally rw pinWidth pc a link ec d : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

local notation "axes" => Fintype.card (Epoch.Cube D)
variable {gridOrder : Fin (GridHosts.tileCount (Fintype.card (Epoch.Cube D)) d) ≃ (Fin (Fintype.card (Epoch.Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D (Fintype.card (Epoch.Cube D)) d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin (Fintype.card (Epoch.Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    {T copies headerFactor Q : ℕ} {schedule : PackedHistoryCircuit.Normalized.SiteSchedule paid}
    (plan : PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan schedule (k+1) r d T copies headerFactor Q)
    (valuation entry totals : Fin (R+1) → ℕ) (old : Fin (R+1) → Fin 81 → Word rw)
    (L : Routing.WireLayout (R+1) r link) (boot : Stripe) (bootBits : Fin (R+1) → List Bool)
    {σ : Type} [Fintype σ] (x : σ → Bool)
local notation3 (prettyPrint := false) "G₀" => tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw)
  (e:=ec) (width:=rw+1) (k:=k) (a:=tail) physical fit indexWidth
variable (bottomTable : (seedBundle (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec)
      (width:=rw+1) (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical
      fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fintype.card (Epoch.Cube D)) d gridOrder pos copies).Tables K)
    (wr : WidthRanges schedule (d+1) T (60*logWidth r (k+1))) (hm : 0 < «m»)
    (widths : ℕ → ℕ) (slots : ∀ j, Machine.Guess schedule (d+1) (fun _ _ => 60*logWidth r (k+1)) j ≃ Fin (widths j))
    {reserve o field : ℕ} (fits : broadcastWidth (fan schedule) widths T ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ Packing.Inherited.FrozenTape.ProgramSchemas.outerPins schedule (d+1)
      (60*logWidth r (k+1)) (Boundary.seedFormat (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw)
        (e:=ec) (width:=rw+1) (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical
        fit ((pairedTableParameters (k+1) s+2)*pinWidth)) gridOrder pos copies) T) (Fin o × Fin field))
    (U deg : ℕ)
local notation3 (prettyPrint := false) "tag" => ParseTable.signedLiteralCode (s:=s) ord
local notation "tiles" => GridHosts.tileCount (Fintype.card (Epoch.Cube D)) d
local notation "bundles" => (fan schedule)^T
local notation "blockSize" => GridHosts.inputBlockWidth r (k+1) axes d
local notation "dB" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))))
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (arena).literal link tiles blockSize (bundles*tiles) dB
local notation3 (prettyPrint := false) "ringHeader" => WorkWords.grouped (CoverScale.sites (Epoch.Cube D) (d+1)) (copies*blockSize)
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G₀ gridOrder pos copies
local notation3 (prettyPrint := false) "input" => plan.frozenStart G₀ gridOrder pos σ
local notation3 (prettyPrint := false) "geo" => (plan.execute G₀ gridOrder pos σ).choose
local notation3 (prettyPrint := false) "seed" => plan.frozenLeaf G₀ gridOrder pos W tag sites edges ports bottomTable x
local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "steps" => plan.compiled.tapeSteps fmt ringHeader key wr hm
local notation3 (prettyPrint := false) "hist" => compile steps T le_rfl (repeatLeaf (fan schedule) input T)
local notation3 (prettyPrint := false) "nativeOrder" => broadcastOrder (fan schedule) widths slots T
local notation3 (prettyPrint := false) "ceiling" => geometryGateCeiling U deg r (k+1)
local notation3 (prettyPrint := false) "table" => reservedGeometryTable hist nativeOrder fits emit x ceiling
local notation3 (prettyPrint := false) "code" => (M).nativeCode seed geo x rfl widths slots fits
local notation3 (prettyPrint := false) "data" => reader.frozenSignedData physical P S fit W pos sites edges ports copies bundles
  headerFactor valuation entry totals old L table boot bootBits (7*(dir).candidates)

set_option maxHeartbeats 1800000 in
/-- The concrete table and source slots are fixed together before the live index,
raw common profile, substituted pin and exterior are assigned. The original
weighted polynomial query, complete public guard, fixed gate count and emitted
packet words hold on this single installation. -/
theorem ChosenReader.frozenInstallation (gateFit : (geometryTable hist nativeOrder fits emit x).size ≤ ceiling) :
    (table).size = ceiling ∧
    (∀ raw : Fin reserve → Bool, GeometryOutput.validBit table (Sum.elim raw Fin.elim0)=true ↔
      ∃! q : (packHistory seed (M).epoch T).Index, (code q).val=raw) ∧
    (∀ q : (packHistory seed (M).epoch T).Index, nativeTableWords table (code q).val = fun i =>
      ParseBatchSort.value (fun j => emit.eval (Sum.elim (Sum.elim x (code q).val)
        (output steps T le_rfl (repeatLeaf (fan schedule) input T) x ((M).packBits seed T le_rfl q))) (i,j))) ∧
    ∀ (F Gadget : Type) [CommRing F] (values : Gadget → F) (u : Fin (R+1)) (pin : Fin indexWidth → Bool)
      (wire : Exterior R r link → Bool),
      let installed := wiringWith physical P data indexWidth link (k+1) ec fit
      (∑ z : W.Hidden pos, (W.seedGrid pos).value
        (fun v b g => interpret values (W.seedTags pos z v b g)) (fun i _ => publicBits installed u pin wire i)) =
      MvPolynomial.map (Int.castRingHom F) (∑ inside : Wires.Edge r 64 rw ec (rw+1) → Bool,
        ∏ i, labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s) (installed.word pin wire inside u i)) := by
  refine ⟨(geometryTable hist nativeOrder fits emit x).reserve_size ceiling gateFit,?_,?_,?_⟩
  · exact plan.frozenProfile_valid G₀ gridOrder pos W tag sites edges ports bottomTable x wr hm widths slots fits emit ceiling
  · exact plan.frozenProfile_words G₀ gridOrder pos W tag sites edges ports bottomTable x wr hm widths slots fits emit ceiling
  · intro F Gadget _ values u pin wire
    exact reader.frozenSignedData_query physical P S fit W pos sites edges ports copies bundles headerFactor valuation
      entry totals old L table boot bootBits (7*(dir).candidates) values u pin wire

section InstalledBoot

open RoutingISA.Evaluator JointHeader BorderVNP.Cube RoutingISA.CompactMachine

variable (task : Fin (R+1) → SignedTaskArena.Layout) (rawBase teamBase totalBase : Fin (R+1) → ℕ)
    (cubeD cubeN cubeBlocks box lanes symbols : ℕ)

local notation3 (prettyPrint := false) "installedGap" => 7*(dir).candidates
local notation3 (prettyPrint := false) "fresh" => StartupArena.next arena+installedGap
local notation3 (prettyPrint := false) "off" => StartupArena.literal arena/4
local notation3 (prettyPrint := false) "ell" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount reserve (Table.size table) o field*rw) r
local notation3 (prettyPrint := false) "st" => Allocation.stripe fresh reserve (Table.size table) o field off ell
local notation3 (prettyPrint := false) "signedOld" u => (task u).extension (rawBase u) (teamBase u) (totalBase u) (old u)
local notation3 (prettyPrint := false) "imageOld" => fun u : Fin (R+1) => CubeHeaderInstall.pinFields (signedOld u)
  (Allocation.stop fresh reserve (Table.size table) o field rw) cubeD (cubeN+1) (lanes*box) cubeBlocks reserve
  (Physical.declarationCap cubeN cubeD cubeBlocks box lanes symbols)
local notation3 (prettyPrint := false) "overlay₀" v => CubeHeaderInstall.jointFields v fresh reserve (Table.size table) o field
  off ell cubeD cubeN cubeBlocks box lanes symbols
local notation3 (prettyPrint := false) "signedExt" => fun u : Fin (R+1) => overlay₀ (signedOld u)
local notation3 (prettyPrint := false) "signedPlace" => fun u : Fin (R+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (signedExt u)
local notation3 (prettyPrint := false) "T₀" => reader.frozenSignedData physical P S fit W pos sites edges ports copies bundles
  headerFactor valuation entry totals imageOld L table boot bootBits installedGap
local notation3 (prettyPrint := false) "geomBits" => fun _ : Fin (R+1) =>
  GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve (Table.size table) o field rw)
    table (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))
local notation3 (prettyPrint := false) "adOff" => adviceOffsetWith physical r 32 64 rw (k+1)
local notation3 (prettyPrint := false) "first" => freeStartWith physical r 32 64 rw (k+1)

set_option maxHeartbeats 2600000 in
/-- Select the physical boot for every live pin from one frozen installation.
The shortened public profile, original private W, all signed and cube fields,
and the reserved reference packet therefore agree on the same sewn wiring. -/
theorem ChosenReader.frozenInstallation_boots (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a boot st) (copyRoom : reader.packetBitCount ≤ r)
    (memFit : (arena).next < 2^rw) (hw : 0<rw) :
    let installed := T₀
    let sewn := SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical fit
      (installed.enrichedFree physical P (k+1) ec link) indexWidth
    let packets := fun u : Fin (R+1) => reader.packetAt (signedPlace u)
    let args := fun u => (arena).unitAddresses adOff (packets u)
    let frame := fun u => sewn.transferFrame u (args u).header (args u).dst
    (∀ u, (args u).Fitted sewn u (packets u) (installed.publicWords u) adOff ∧
      packetUnitBudget (args u).advice.count rw (frame u)
        (sewn.pinLayout u (args u).ibase (args u).hbase (args u).starbase) ≤ installed.limit.val) →
    ∃ B : (pin : Fin indexWidth → Bool) → (x : {z // PositiveExterior sewn args pin rw z}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver sewn installed.publicWords installed.registers args pin x.val u,
    ∀ pin x u, let ad := args u
      let F := sewn.processorFields u pin x.val ad.ibase ad.hbase ad.starbase
      let pub := installed.publicWords u
      let hdr := observed L x.val fixed
      let mem := (B pin x u).memory
      (B pin x u).used ≤ installed.limit.val ∧ BootHeaderState F (frame u) ad.advice (packets u) pub hdr (B pin x u).out mem ∧
        JointImage dir first a boot st (bootBits u) (geomBits u) strings u.val F ∧
        LocalRow.BootPins pub (frame u) (signedExt u) hdr mem ∧
        ∀ j : Fin 81, mem ((pub 0).val+31+j.val) = (task u).extension (rawBase u) (teamBase u) (totalBase u)
          (overlay₀ (old u)) j := by
  intro installed sewn packets args frame ready
  let runs := reader.frozenSignedBoot physical P S fit W pos sites edges ports copies bundles headerFactor
    valuation entry totals old L table boot bootBits installedGap task rawBase teamBase totalBase cubeD cubeN cubeBlocks box
    lanes symbols fixed regions copyRoom memFit hw ready
  exact ⟨fun pin => (runs pin).choose,fun pin => (runs pin).choose_spec⟩

end InstalledBoot

end Diagonal

end BorderVNP
end Computability
end OAI

end
