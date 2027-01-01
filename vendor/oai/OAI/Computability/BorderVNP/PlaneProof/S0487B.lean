module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0481B
public import OAI.Computability.BorderVNP.PlaneProof.S0467B
public import OAI.Computability.BorderVNP.PlaneProof.S0475
public import OAI.Computability.BorderVNP.PlaneProof.S0104
public import OAI.Computability.BorderVNP.PlaneProof.S0479
public import OAI.Computability.BorderVNP.PlaneProof.S0482
public import OAI.Computability.BorderVNP.PlaneProof.S0466B
public import OAI.Computability.BorderVNP.PlaneProof.S0482B
public import OAI.Computability.BorderVNP.PlaneProof.S0429B
public import OAI.Computability.BorderVNP.PlaneProof.S0279

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenSuppliedRoom

/-! # The real sewn port bank and all original opaque rows fit the selected cell stride -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Branch Crossing Cover Shortening Shortening.Adaptive Packing PhysicalEpochs Packing.DeckGrid
open Diagonal Diagonal.CellEntries Diagonal.ExternalSew GridHosts TeamContraction TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP BorderVNP.Epoch BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r k pins link a regs w ec width s copies T d header Q : ℕ} (plan : SeedPlan S (k+1) r d T copies header Q)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => tileCount (Fintype.card (Cube D)) d
local notation "G₀" => tapeTemplate p fit pins
variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
    {σ : Type} [Fintype σ] (x : σ → Bool)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies=R+1)
local notation "M" => plan.compiled.machine
local notation "leaf" => plan.frozenLeaf G₀ order position W code siteID edgeID portID table x

local notation3 (prettyPrint := false) "geom" => (plan.execute G₀ order position σ).choose.eval x

variable {c : ℕ} (loads : plan.SewnCellLoads count link)
    (q : (packHistory (plan.frozenLeaf (tapeTemplate p fit pins) order position W code siteID edgeID portID table x)
      plan.compiled.machine.epoch T).Index)
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin c)
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins:=pins) p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "state" => ((packHistory leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((state).route.origin v))

include loads in
/-- The supplied bank is bounded by the expanded records of this very frozen leaf, including
all physical ports at its reached, numbered cell. -/
theorem frozen_signed_supplied_width (v : Fin c) :
    Packing.CellAddresses.suppliedSize net cell v ≤ TeamScales.width (k+1) (1/5) := by
  let tile (z : (net).Site) := reduceMove (depth S (d+1) T) ((state).route.origin z)
  have test : (fun z : (net).Site => cell z=v) = (fun z => tile z=number.symm v) :=
    funext fun _ => propext number.eq_symm_apply.symm
  have measured := (loads G₀ order position W code siteID edgeID portID table geom (leaf).property q (number.symm v)).2
  have supplied (prior payload : (net).Site → ℕ) :
      Packing.CellAddresses.suppliedSize net cell v ≤ localRecords net true prior payload (fun z => tile z=number.symm v) := by
    rw [←test]
    exact (Nat.le_add_left ..).trans (Packing.CellAddresses.wireCapacity_le net cell v prior payload)
  exact (supplied _ _).trans measured

include loads in
/-- Both size premises of private publication for the actual receiving cell. The full
scanner visits every original row. The cell writer retains just its own placed rows. -/
theorem frozen_signed_placement_extents {J bytes gap extent : ℕ} (original : Fin J → (net).Site)
    (full : ∀ supplied ≤ TeamScales.width (k+1) (1/5), supplied+gap+J*bytes ≤ extent) :
    ∀ v, (Packing.CellAddresses.suppliedSize net cell v+gap+
      (∑ j, if cell (original j)=v then bytes else 0) ≤ extent) ∧
      Packing.CellAddresses.suppliedSize net cell v+gap+J*bytes ≤ extent := by
  intro v
  have bound := full _ <| plan.frozen_signed_supplied_width p fit W position code siteID edgeID portID table x free
    count loads q number v
  have localRows : (∑ j, if cell (original j)=v then bytes else 0) ≤ J*bytes := by
    calc
      _ ≤ ∑ _ : Fin J, bytes := Finset.sum_le_sum fun j _ => by split <;> simp
      _ = _ := by simp
  exact ⟨(Nat.add_le_add_left localRows _).trans bound,bound⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

namespace Diagonal

open Crossing Cover Epoch TeamScales Packing DeckGrid Inherited Filter ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The actual stride pays for the supplied lanes, the signed report gap and
all original descriptions, even in a scanner that visits the entire original
roster independently of the actual placement. -/
theorem JointSchedule.eventually_frozen_supplied_directory (b : JointSchedule s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let T := epochs s.τ n
      let axes := Fintype.card (Cube D)
      let tiles := GridHosts.tileCount axes d
      let J := (epochCopies S)^T*tiles
      let bytes := seedDescriptionWidth n r axes d (header*logWidth r n)
        (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
      ∀ gap supplied : ℕ, gap ≤ n^2 → supplied ≤ TeamScales.width n (1/5:ℝ) →
        supplied+gap+J*bytes ≤ 3*(r*n)^2+1 := by
  filter_upwards [b.eventually_programSeedStorage header,b.eventually_lengths 0,eventually_ge_atTop 15] with n stored geom hn
  intro r d T axes tiles J bytes gap supplied hg hsup
  have pos : 1≤n := by omega
  have hr : 1≤r := stretch_one ..
  have rn : n≤r*n := Nat.le_mul_of_pos_left n hr
  have exponent : 2*(s.α:ℝ)≤1 := by linarith [s.alpha_small]
  have num : b.physical.teamsPred n+1 ≤ n := by
    exact_mod_cast geom.teams.2.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast pos) exponent).trans_eq (Real.rpow_one _))
  have teams : width n s.α * (epochCopies S)^T ≤ n := by
    rw [(b.sizes pos).1] at num
    exact num
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast pos
  have one : width n (1/5:ℝ) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have alpha : 0≤(s.α:ℝ) := by exact_mod_cast s.alpha_pos.le
  have ls : literal s.α n ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : 1-(s.α:ℝ)/3 ≤ 1)).trans_eq (Real.rpow_one _))
  have paid : J*bytes ≤ width n s.α*(epochCopies S)^T*r*(literal s.α n/2) := stored.2.2.2.2
  have tot : J*bytes ≤ (r*n)^2 := by
    calc
      _ ≤ n*r*n := paid.trans (Nat.mul_le_mul (Nat.mul_le_mul_right r teams) ((Nat.div_le_self _ _).trans ls))
      _ ≤ _ := by rw [Nat.mul_comm n r,pow_two]; exact Nat.mul_le_mul_left _ rn
  have small : supplied ≤ (r*n)^2 := by
    exact (hsup.trans one).trans (rn.trans (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hr pos)))
  have reserved := hg.trans (Nat.pow_le_pow_left rn 2)
  omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPhysicalUnitClock

/-! # Site-independent length of the transmitted packet unit check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator TeamScales TeamSite Filter
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

set_option maxRecDepth 4000

variable {Q Γ : Type} [Fintype Q] {m g r n R w e d : ℕ} {α ξ : ℝ}
variable (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
local notation "P" => Code.program (withStartup eval)
local notation "physical" => TimedProcessor.machine P lib mark
local notation "a" => freeWidth physical α 32 64 r w n
local notation "l" => link ξ (R+1) n
local notation "off" => adviceOffsetWith physical r 32 64 w n
variable (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark) ((withStartup eval).slots+1) 64 32 α ξ r n R w e)
variable (header copied : ℕ) (pack : Fin (R+1) → ReferencePacket w d)
local notation "arena" => programArena physical R r w n a l header copied
local notation "args" => fun u : Fin (R+1) => StartupArena.unitAddresses arena off (pack u)
local notation "encoded" => fun (extra : Fin (R+1) → Arg → Word w) u =>
  PacketOperands.bank (StartupArena.operands arena u off (pack u)) (extra u)


/-- The physical unit check inspects all partner blocks, the common header
and every pin. Its cost is independent of any literal, numeric pin value,
or address of the stored reader program. -/
def lengthUnitBudget (teams processors ell hdr pins bits copied : ℕ) :=
  packetUnitBudget copied bits (⟨0,teams,processors,0,ell,hdr,0⟩ : BroadcastFrame)
    (⟨0,teams,processors,0,ell,pins,0,0,0⟩ : Layout)

/-- Extract the numerical budget from the actual readiness certificate on
the chosen geometry, reserving the same tick for every team and exterior. -/
theorem AllocatedPacketReady.lengthClock (ready : AllocatedPacketReady eval lib mark geo header copied pack) :
    lengthUnitBudget (R+1) r l header d w copied ≤ ticks ξ r n := by
  let S := TimedProcessor.scaleData P lib mark geo (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ => false) (fun _ _ _ => false)
  exact (ready S (fun _ _ => 0) 0).2

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorOwnedContinuation

/-! # The true padding branch of the finite-field continuation

After the owned groups have returned, the four physical tests and writers
continue to the report choices and private calls exactly when the padded
ends have their required values. A failed test contributes the empty sum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open VPVNP.BurstRAM RoutingISA TeamContraction BorderVNP.Cube
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F] {w dim b h K s : ℕ}
variable (pub : Arg → Word w) (N : ℕ) (bank : Bank w) (mem : Memory w)

/-- The actual instructions following the cube's owned-group table in the assembled branch. -/
def codeFor (tasks : Code) : Code := .seq OpenSuffix.code (.seq tasks privateReturns)

section
variable (codec : Cells.Codec) (tasks : Code)
local notation "clib" => Cells.library F codec
local notation "cret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) clib fuel

/-- Reassociate the actual assembled code at its two native boundaries,
preserving the charged physical histories and all fetched scalar factors. -/
theorem at_owned_stage (table : TableEntry dim b h K s → F) (ticks burst clock : ℕ) :
    boundedWeight pub clib cret fuel (.seq (openCells table) (.seq tasks privateReturns)) bank mem ticks burst clock =
    boundedWeight pub clib cret fuel (.seq (CubeDeck.install table) (.seq (TeamRows.ownedGroups dim b h K s) (codeFor tasks))) bank mem ticks burst clock :=
  (reassociate_boundedWeight pub clib cret fuel [CubeDeck.install table,TeamRows.ownedGroups dim b h K s]
    OpenSuffix.code (.seq tasks privateReturns) bank mem ticks burst clock).symm

variable (H : OpenSuffix.Inputs) (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
variable (ticks burst clock : ℕ)
local notation "valid" => Padding.Layout.Valid (Padding.Layout.fromFrame (Fin.val (pub 0)) (readings mem)) (readings mem)
local notation "testCost" => OpenSuffix.Inputs.cost H (Fin.val (pub 0)) (readings mem)
local notation "Prefix" => Evaluator.BoundedReturns OpenSuffix.code pub mac bank mem ticks burst clock

include ready in
/-- A rejected padding assignment has exactly zero field contribution at every
native resource allowance. -/
theorem rejected_stage (fail : ¬valid) :
    boundedWeight pub clib cret fuel (codeFor tasks) bank mem ticks burst clock=0 := by
  have no (x : Prefix) : False := fail (((OpenSuffix.run H ready).sound x.val.property).1)
  exact (boundedWeight_seq pub clib OpenSuffix.code (.seq tasks privateReturns) bank mem ticks burst clock cret fuel).trans
    (Finset.sum_eq_zero fun x _ => (no x).elim)

include ready in
/-- On valid padded ends the native public suffix has exactly one returning
history, and the report program starts from its true bank and final RAM with
the exact residual clock. -/
theorem passing_stage (pass : valid) (fits : testCost ≤ ticks) :
    ∃ z : Evaluator.Returns OpenSuffix.code pub mac bank mem,
      readings z.val.2.2=H.image (pub 0).val (readings mem) ∧ traceCost z.val.1 ≤ testCost ∧
      boundedWeight pub clib cret fuel (codeFor tasks) bank mem ticks burst clock =
        boundedWeight pub clib cret fuel (.seq tasks privateReturns) z.val.2.1 z.val.2.2
          (ticks-traceCost z.val.1) burst clock := by
  have test : TestRun pub mac OpenSuffix.code bank mem testCost valid (fun z => z.mem=H.image (pub 0).val (readings mem)) := OpenSuffix.run H ready
  obtain ⟨es,t,mt,run,cost,result⟩ := test.complete pass
  let z : Evaluator.Returns OpenSuffix.code pub mac bank mem := ⟨⟨es,t,mt⟩,run⟩
  have unsigned : OpenSuffix.code.unsigned=true := by decide
  have det : OpenSuffix.code.deterministic=true := by decide
  have cap : Within ticks burst clock es := ⟨cost.trans fits,fun e he => (run.deterministic_extra det e he).le.trans (Nat.zero_le _),
    fun e he => by rw [(run.unsigned_events unsigned e he).1]; exact Nat.zero_le _⟩
  let p : Prefix := ⟨z,cap⟩
  have only (x : Prefix) : x=p := by
    obtain ⟨«as»,regs,ram⟩ := x.val.property.unique_of_deterministic det run
    exact Subtype.ext (Subtype.ext (Prod.ext «as» (Prod.ext regs ram)))
  refine ⟨z,result,cost,?_⟩
  let := Fintype.ofFinite Prefix
  rw [codeFor,boundedWeight_seq,Finset.sum_eq_single p]
  · change weight pub clib cret fuel OpenSuffix.code bank es * _ = _
    rw [weight_native pub clib cret fuel run (OpenSuffix.code.nativeOnly_of_unsigned unsigned),one_mul]
  · intro x _ ne
    exact (ne (only x)).elim
  · intro out; exact (out (Finset.mem_univ _)).elim

end

/-- The actual instructions following the cube's owned-group table in the assembled branch. -/
def code : Code := .seq OpenSuffix.code (.seq prepareTasks privateReturns)

section
variable (codec : Cells.Codec)
local notation "clib" => Cells.library F codec
local notation "cret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) clib fuel

/-- Reassociate the actual assembled code at its two native boundaries,
preserving the charged physical histories and all fetched scalar factors. -/
theorem at_owned_for (table : TableEntry dim b h K s → F) (ticks burst clock : ℕ) :
    boundedWeight pub clib cret fuel (.seq (openCells table) (.seq prepareTasks privateReturns)) bank mem ticks burst clock =
    boundedWeight pub clib cret fuel (.seq (CubeDeck.install table) (.seq (TeamRows.ownedGroups dim b h K s) code)) bank mem ticks burst clock :=
  at_owned_stage pub N bank mem codec prepareTasks table ticks burst clock

variable (H : OpenSuffix.Inputs) (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
variable (ticks burst clock : ℕ)
local notation "valid" => Padding.Layout.Valid (Padding.Layout.fromFrame (Fin.val (pub 0)) (readings mem)) (readings mem)
local notation "testCost" => OpenSuffix.Inputs.cost H (Fin.val (pub 0)) (readings mem)
local notation "Prefix" => Evaluator.BoundedReturns OpenSuffix.code pub mac bank mem ticks burst clock

include ready in
/-- A rejected padding assignment has exactly zero field contribution at every
native resource allowance. -/
theorem rejected_for (fail : ¬valid) :
    boundedWeight pub clib cret fuel code bank mem ticks burst clock=0 :=
  rejected_stage (F:=F) pub N bank mem codec prepareTasks H ready ticks burst clock fail

include ready in
/-- On valid padded ends the native public suffix has exactly one returning
history, and the report program starts from its true bank and final RAM with
the exact residual clock. -/
theorem passing_for (pass : valid) (fits : testCost ≤ ticks) :
    ∃ z : Evaluator.Returns OpenSuffix.code pub mac bank mem,
      readings z.val.2.2=H.image (pub 0).val (readings mem) ∧ traceCost z.val.1 ≤ testCost ∧
      boundedWeight pub clib cret fuel code bank mem ticks burst clock =
        boundedWeight pub clib cret fuel (.seq prepareTasks privateReturns) z.val.2.1 z.val.2.2
          (ticks-traceCost z.val.1) burst clock :=
  passing_stage (F:=F) pub N bank mem codec prepareTasks H ready ticks burst clock pass fits
end

local notation "clib" => Cells.library F
local notation "cret" => Cells.terminals F
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) clib fuel

/-- Reassociate the actual assembled code at its two native boundaries,
preserving the charged physical histories and all fetched scalar factors. -/
theorem at_owned (table : TableEntry dim b h K s → F) (ticks burst clock : ℕ) :
    boundedWeight pub clib cret fuel (.seq (openCells table) (.seq prepareTasks privateReturns)) bank mem ticks burst clock =
    boundedWeight pub clib cret fuel (.seq (CubeDeck.install table) (.seq (TeamRows.ownedGroups dim b h K s) code)) bank mem ticks burst clock :=
  at_owned_for pub N bank mem .dense table ticks burst clock

variable (H : OpenSuffix.Inputs) (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
variable (ticks burst clock : ℕ)
local notation "valid" => Padding.Layout.Valid (Padding.Layout.fromFrame (Fin.val (pub 0)) (readings mem)) (readings mem)
local notation "testCost" => OpenSuffix.Inputs.cost H (Fin.val (pub 0)) (readings mem)
local notation "Prefix" => Evaluator.BoundedReturns OpenSuffix.code pub mac bank mem ticks burst clock

include ready in
/-- A rejected padding assignment has exactly zero field contribution at every
native resource allowance. -/
theorem rejected (fail : ¬valid) :
    boundedWeight pub clib cret fuel code bank mem ticks burst clock=0 :=
  rejected_for (F:=F) pub N bank mem .dense H ready ticks burst clock fail

include ready in
/-- On valid padded ends the native public suffix has exactly one returning
history, and the report program starts from its true bank and final RAM with
the exact residual clock. -/
theorem passing (pass : valid) (fits : testCost ≤ ticks) :
    ∃ z : Evaluator.Returns OpenSuffix.code pub mac bank mem,
      readings z.val.2.2=H.image (pub 0).val (readings mem) ∧ traceCost z.val.1 ≤ testCost ∧
      boundedWeight pub clib cret fuel code bank mem ticks burst clock =
        boundedWeight pub clib cret fuel (.seq prepareTasks privateReturns) z.val.2.1 z.val.2.2
          (ticks-traceCost z.val.1) burst clock :=
  passing_for (F:=F) pub N bank mem .dense H ready ticks burst clock pass fits

end FiniteEvaluator.OwnedContinuation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorMergedHostRows

/-! # Field host factors from the actual owned-row RAM

The signed dispatch scans global call rows. The field scanner traverses compact
local rows. Both products use the same physical cell, by the rank computed from
the stored owner column. The local matrix comes from the bit-major report bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket.Supplement TeamRAM
open scoped Classical BigOperators

variable {F : Type*} [Field F] [Fintype F] {Orig : Type} {w : ℕ}

/-- The product of native signed validators on the physical global owner scan,
expressed in the compact local rank of each true seven-word task row. -/
theorem owned_product (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (m : Memory w)
    (value : ℕ → ℤ) (owners : ∀ c < l.cells, (m (l.call c)).val=l.owner raw c) :
    let f := (⟨l.team,l.calls,l.cells⟩ : CellDispatch.Frame)
    ((f.ownedRows m 0 f.count).map (fun c => value (l.before raw c))).prod =
      ∏ i : Fin (l.before raw l.cells), value i.val := by
  intro f
  have addr (i : Fin f.count) : f.address i.val=l.call i.val := by
    simp [f,CellDispatch.Frame.address,TypedTaskBuilder.Layout.call,Nat.add_comm,Nat.mul_comm]
  have eq := f.ownedRows_product m (Equiv.refl (Fin l.cells)) (fun c => value (l.before raw c))
    (fun c => l.owner raw c.val) (fun c => value (l.before raw c.val))
    (fun i => (addr i) ▸ owners i.val i.isLt) (fun _ _ => rfl)
  refine eq.trans ?_
  change (∏ c : Fin l.cells, if l.owner raw c.val=l.team then value (l.before raw c.val) else 1)=_
  rw [← Finset.prod_filter,Finset.prod_subtype (p:=fun c : Fin l.cells => l.owner raw c.val=l.team) _ (by simp)]
  exact (TypedTaskBuilder.ownedOrder l raw).prod_comp (fun i => value i.val)

/-- The signed validator and scalar products on the true RAM have one joint
factor for each local ownership ordinal. -/
theorem hostFactor_rows (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (owned : ℕ → Batch.Owned Orig)
    (supplied : ℕ → List Bool) (digits : ℕ → ℕ) (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool)
    (pub : Arg → Word w) (m : Memory w) (frame : CellDispatch.Frame.ofMemory pub m=⟨l.team,l.calls,l.cells⟩)
    (owners : ∀ c < l.cells, (m (l.call c)).val=l.owner raw c) :
    (inputs l raw owned supplied digits claims).hostFactor pub m =
      ∏ i : Fin (l.before raw l.cells), ((TypedBatch.cellInput (owned i.val).placed).weight : F) *
        Merged.reportScalar (digits i.val) (claims i.val) := by
  rw [Cells.Inputs.hostFactor,frame]
  let count := l.before raw l.cells
  let validator := fun i => (TypedBatch.cellInput (owned i).placed).weight
  change (((((⟨l.team,l.calls,l.cells⟩ : CellDispatch.Frame).ownedRows m 0 l.cells).map
      (fun c => validator (l.before raw c))).prod : ℤ) : F) *
      ((List.range count).map (fun i => Merged.reportScalar (digits i) (claims i))).prod=_
  rw [owned_product l raw m validator owners,Int.cast_prod]
  have rng : List.range count=List.ofFn (fun i : Fin count => i.val) := by
    apply List.ext_getElem <;> simp
  rw [rng,List.map_ofFn,List.prod_ofFn,← Finset.prod_mul_distrib]
  rfl

/-- Exact host factors at the true memory returned by the supplemental splice.
The global owner words used here were written by the task producer and
survive the actual splice. -/
theorem hostFactor_after_splice (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (owned : ℕ → Batch.Owned Orig)
    (supplied : ℕ → List Bool) (digits : ℕ → ℕ) (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool)
    (pub : Arg → Word w) (m : Memory w) (published : readings m=l.published raw)
    (apart : MetaOutside l (l.before raw l.cells) owned) {n : ℕ}
    (ready : Cells.Prepared (inputs l raw owned supplied digits claims) pub
      (Batch.written m (fun j => (owned j).cell) (l.before raw l.cells)) n) :
    let after := Batch.written m (fun j => (owned j).cell) (l.before raw l.cells)
    (inputs l raw owned supplied digits claims).hostFactor pub after =
      ∏ i : Fin (l.before raw l.cells), ((TypedBatch.cellInput (owned i.val).placed).weight : F) *
        Merged.reportScalar (digits i.val) (claims i.val) := by
  intro after
  apply hostFactor_rows
  · unfold CellDispatch.Frame.ofMemory
    rw [show (pub 0).val=l.frame from ready.pointer]
    congr 1
    · exact ready.fields.outer.1
    · exact ready.fields.outer.2.2.1
    · exact ready.fields.outer.2.2.2.1
  · intro c hc
    have kept := Batch.preserve m (fun j => (owned j).cell) (i:=0) (Nat.zero_le (l.before raw l.cells))
      (l.call c) (fun j _ hj => ((apart j hj).2.2 c hc).2)
    change readings after (l.call c)=_
    rw [show readings after (l.call c)=readings m (l.call c) from congrArg Fin.val kept,published]
    exact l.published_owner raw ready.room hc

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end
