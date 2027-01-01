module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0472
public import OAI.Computability.BorderVNP.PlaneProof.S0415B
public import OAI.Computability.BorderVNP.PlaneProof.S0320
public import OAI.Computability.BorderVNP.PlaneProof.S0474
public import OAI.Computability.BorderVNP.PlaneProof.S0446B
public import OAI.Computability.BorderVNP.PlaneProof.S0475
public import OAI.Computability.BorderVNP.PlaneProof.S0391
public import OAI.Computability.BorderVNP.PlaneProof.S0475B
public import OAI.Computability.BorderVNP.PlaneProof.S0417
public import OAI.Computability.BorderVNP.PlaneProof.S0359
public import OAI.Computability.BorderVNP.PlaneProof.S0085
public import OAI.Computability.BorderVNP.PlaneProof.S0460B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockArguments

/-! # Finite argument and probe charges at every actual preparing return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

private theorem constantField_slots (f : Word 8) (xs : List ℕ) : (Constants.atField f xs).unitCostPath=true := by
  have literal (bs : List Bool) : (Constants.literal bs).unitCostPath=true := by
    induction bs with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [Constants.literal,Code.unitCostPath,ih]
  have words : (Constants.emitWords xs).unitCostPath=true := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [Constants.emitWords,Constants.emitWord,Code.unitCostPath,literal,ih,Bool.and_self]
  change (true && (true && (Constants.emitWords xs).unitCostPath))=true
  rw [words]; rfl

/-- Installing the fixed cube lookup table uses its static number of
instructions, even before making any assertion about the data words. -/
theorem constants_charge {w n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r m es t mt}
    (run : Runs pub mac (CubeConstants.install id) r m es t mt) :
    traceCost es ≤ (CubeConstants.install id).slots :=
  run.cost_le_slots (by simp only [CubeConstants.install,Code.block,Code.unitCostPath,constantField_slots,Bool.and_self])

open CellPacket.Supplement.Batch CellDispatch CompactMachine CellSparse

/-- The probes budgeted for the *next* private call directory is already
controlled by the physical argument lengths in this return, even when
a later private call rejects. This is the bound required before the
private histories are enumerated. -/
theorem preparedDirectory_charge {w count table controls n : ℕ} {Site : Type}
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (owned : ℕ → Owned Site) (cells : ℕ → CellInput) (frame : (pub 0).val+92 < 2^w)
    (pointer : readings m ((pub 0).val+92)+11 < 2^w)
    (width : readings m ((pub 0).val+30)=w) (len : readings m ((pub 0).val+90)=count)
    (base : readings m ((pub 0).val+89)=table) (ctrl : readings m (readings m ((pub 0).val+92)+11)=controls)
    (taskFit : table+7*count ≤ 2^w) (controlFit : controls+4*count ≤ 2^w)
    (init : ∀ i < count, Initial (owned i) table controls i m)
    (alloc : Allocation (pub 0).val table controls count w owned) :
    let rows := fun i => (owned i).typed
    let patched := written m (fun i => (owned i).cell) count
    let f := Frame.ofMemory pub patched
    TypedBatch.PlacedRows pub patched rows count n cells → TypedBatch.ControlLayout pub patched rows count →
    ∀ {es t mt}, Runs pub mac prepareArguments s m es t mt →
      traceCost es+privateDirectoryTicks pub mt ≤ nativeCharge owned f mt count := by
  intro rows patched f placed control es t mt run
  obtain ⟨fs,u,first,cost,_,_⟩ := prepareArguments_run (pub:=pub) (mac:=mac) s m owned frame pointer width len base ctrl
    taskFit controlFit init alloc
  obtain ⟨events,_,image⟩ := run.unique_of_deterministic (by decide) first
  subst mt
  rw [events]
  have burst := placed.total_burst_le alloc.typed (fun i hi => (init i hi).typedRoom.2) control
  have survives := control.survives.1
  unfold privateDirectoryTicks
  change traceCost fs + (17+7*(Frame.ofMemory pub (TypedBatch.written patched rows count)).count+
    4*((Frame.ofMemory pub (TypedBatch.written patched rows count)).ownedRows _ 0
      (Frame.ofMemory pub (TypedBatch.written patched rows count)).count).length+
    (_ : List ℕ).sum) ≤ _
  rw [survives]
  exact Nat.add_le_add cost (Nat.add_le_add_left burst _)

/-- The preparing windows contain all public bundle and task directory
instructions, local cube work, reports and subsequent private probes. -/
theorem argument_window {w p d X R params expWidth global localCount units prep reports
    fixed owned pad host bundle controls taskDir bundles cables F U : ℕ}
    (cube : owned+pad+host ≤ 82*cables+F*U)
    (bundleCap : bundle ≤ Packing.BundleDirectory.setup.slots+16*global+30*bundles+1)
    (controlsCap : controls ≤ CellControlRows.setup.slots+global*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots)
    (tasksCap : taskDir ≤ TypedTaskBuilder.setup.slots+global*(TypedTaskBuilder.body.slots+1)+2)
    (globalFit : global ≤ 2^p) (localFit : localCount ≤ global)
    (unitFit : units ≤ 2*(w+1)*(2^p+2^d)+18*(w+1)*X+3*X+2*(1000000*X/256)+R*(params*expWidth))
    (preparing : prep ≤ 64+11*global+100*localCount+308*units)
    (report : reports ≤ 54+79*localCount+105*2^p+516*X+131*(R*(params*expWidth))) :
    fixed+owned+pad+host+bundle+controls+reports+taskDir+prep ≤
      fixed+argumentDirectory global bundles+(82*cables+F*U)+cellWork w (2^p+2^d) (R*(params*expWidth)) X := by
  have cell := signed_cell_charge globalFit localFit unitFit preparing report
  unfold argumentDirectory cellWork
  omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedCountWordRoom

/-! # The address of the last signed count in a compact cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Cover Crossing Epoch TeamScales Packing Inherited DeckGrid
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

private theorem four_mul_le_two_pow {k : ℕ} (hk : 4 ≤ k) : 4*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The complete cell stack followed by one full hardware word per fixed
gadget fits in the native count-marker address, for all larger word choices
on the same calibrated processor and all sufficiently large lengths. -/
theorem JointSchedule.eventually_signed_count_room (b : JointSchedule s E deg Q A B j) (header gadgets : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let L := S.publicProgramFactor^(epochs s.τ n)*initialMass (D:=D) n r d (width n s.α) header
      ∀ w ≥ 60*logWidth r n, 15*L + gadgets*w ≤ 2^w := by
  filter_upwards [b.eventually_programSeedStorage header,eventually_ge_atTop (gadgets+1)] with n storage hn
  intro r d L w hw
  have npos : 1≤n := by omega
  have small : width n (1/5:ℝ) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast npos : 1≤(n:ℝ))
      (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have measured : 7*L ≤ width n (1/5:ℝ) := storage.2.1
  have cap : L≤n := by omega
  let h := logWidth r n
  have hr : 1 ≤ r := stretch_one ..
  have hpos : 1 ≤ h := (GeometryAdviceRate.indexWidths hr npos).1
  have dom : n ≤ 2^h := (Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)).le
  change 60*h ≤ w at hw
  have units := four_mul_le_two_pow (k:=w-h) (by omega)
  calc
    15*L+gadgets*w ≤ 15*2^h+2^h*w :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (cap.trans dom)) (Nat.mul_le_mul_right _ ((by omega : gadgets ≤ n).trans dom))
    _ = 2^h*(15+w) := by ring
    _ ≤ 2^h*2^(w-h) := Nat.mul_le_mul_left _ ((by omega : 15+w ≤ 4*(w-h)).trans units)
    _ = 2^w := by rw [←pow_add,show h+(w-h)=w by omega]

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenRawLabelEnvelope

/-! # The chosen signed seed pays the native label scanner on its actual public history -/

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

variable {X c : ℕ} (widths : plan.SewnWidths count link X (1/2))
    (q : (packHistory (plan.frozenLeaf (tapeTemplate p fit pins) order position W code siteID edgeID portID table x)
      plan.compiled.machine.epoch T).Index)
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin c)
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins:=pins) p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "state" => ((packHistory leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((state).route.origin v))

include widths in
/-- Integral width of the real numbered-cell network, after installing any late private
literals on the signed template and selecting any path back to the frozen initial state. -/
theorem frozen_signed_intercell_width : intercellWidth net cell ≤ (R+1)*X := by
  let tile (v : (net).Site) := reduceMove (depth S (d+1) T) ((state).route.origin v)
  have ren : intercellWidth net cell = intercellWidth net tile := by
    unfold intercellWidth
    congr 1
    funext edge
    exact propext (not_congr number.injective.eq_iff)
  rw [ren]
  exact (widths G₀ order position table geom (leaf).property q).2.2 le_rfl

include widths in
/-- All intermediate arithmetic of the candidate label program is in range
when fed the actual numbered sewn network used by the terminal writer. -/
theorem frozen_signed_label_envelope {ar : RoutingISA.CubeArena.Layout} {dir : Directory.Layout}
    {w₀ next profile gates outs field : ℕ}
    (room : SelectedRawWriterRoom ar dir w₀ X next profile gates outs field) (teams : dir.teams = R+1) :
    BorderVNP.Cube.LabelIndex.wordEnvelope ar.alphabet
      (intercellWidth net cell+dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^w₀ := by
  apply room.labels
  rw [teams]
  have cap := plan.frozen_signed_intercell_width p fit W position code siteID edgeID portID table x free
    count widths q number
  exact cap.trans (Nat.mul_le_mul_right X (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNativeGuard

/-! # Guard and geometry of the native tape node on arbitrary histograms

The work-width and record writers retain the geometric circuit's outputs
for every child array and every guessed histogram. On admissible child
geometry the retained guard therefore recognizes the named run's codec.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows PackedHistoryCircuit VPVNP.VerifierNetwork
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0376 (shape)
open scoped Classical

private theorem jointAt_project {D m k V V' E n np w : ℕ} [NeZero D] {K : Type} [Field K]
    {A B Old : Type} [Fintype A] [Fintype B] [Fintype Old]
    (e : Crossing.PaidIdentity K D m) (seed : A ↪ Fin n) (p : Ports np)
    (eq : V' = siteCapacity e (k*V) n) (fit : V' ≤ 2^w)
    (geom : Frame ((Fin k × Old) ⊕ (A × Fin e.count × Fin w)) (SavedPins B V' E w ⊕ Unit))
    (y : Fin k → WithWidths Old V w → Bool) (g : A × Fin e.count × Fin w → Bool)
    (z : SavedPins B V' E w ⊕ Unit) :
    (jointAt e seed p eq fit geom).eval (Sum.elim (fun t => y t.1 t.2) g) (Sum.map Sum.inl id z) =
      geom.eval (Sum.elim (fun t => y t.1 (.inl t.2)) g) z := by
  subst V'
  let x := Sum.elim (fun t : Fin k × WithWidths Old V w => y t.1 t.2) g
  have hx : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
  have projected : (shape (k := k) (V := V) (n := n) (E := E) (w := w) (A := A) (B := B) (Old := Old) e geom).eval x =
      geom.eval (Sum.elim (fun t => y t.1 (.inl t.2)) g) := by
    funext z
    rw [shape, Frame.subst_eval]
    congr 1
    funext t
    cases t <;> exact Frame.initial_eval _ x _
  change (jointNode e seed (p.parallel k V).host (p.parallel k V).width fit geom).eval x _ = _
  rcases z with z | u
  · simp only [Sum.map_inl, jointNode, Retained.joint_geometry, hx, projected]
  · cases u
    simp only [Sum.map_inr, id_eq, jointNode, Retained.joint_flag, hx, projected]

end Packing.Inherited.WorkWords

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.Inherited Packing.Inherited.FrozenTape
open Packing.Inherited.WorkWords NamedKernel Physical VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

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

variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
    (edgeRect : ∀ j : Fin b,E (j.val+1)=edgeCapacity e (k*E j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
    (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)
variable (y : Fin k → S.Output (path.StatePins last high V E w i.val) (V i.val) w w → Bool)
    (g : Words (ProgramSchemas.Seeds path last high i) e.count w → Bool)

local notation3 (prettyPrint := false) "result" => node r i S header leaf rect edgeRect fits hm
local notation3 (prettyPrint := false) "full" => Sum.elim (fun t : Fin k × child => y t.1 t.2) g
local notation3 (prettyPrint := false) "prior" => fun t : Fin k × geo i.val => y t.1 (.inl (.inl t.2))

private theorem widthStep_project (z : (geo (i.val+1)) ⊕ Unit) :
    (widthStep r i S header rect fits).eval full (Sum.map Sum.inl id z) = (nodes i).eval (Sum.elim prior g) z := by
  let select := Sum.map (fun t : Fin k × ww i.val => ((t.1,Sum.inl t.2) : Fin k × child)) (id : Words (A i) e.count w → _)
  let old := fun (j : Fin k) (t : ww i.val) => y j (.inl t)
  have assigned : (Frame.initial select).eval full = Sum.elim (fun t => old t.1 t.2) g := by
    funext t
    cases t <;> exact Frame.initial_eval select full _
  unfold widthStep
  rw [Frame.subst_eval, assigned]
  exact WorkWords.jointAt_project e (r.widthSeed i).toEmbedding (header.nested k V i.val) (rect i) (fits i)
    (nodes i) old g z

/-- The native node tests every guess with the named geometric circuit's own guard. -/
theorem node_guard : (result).eval full (.inr ()) = (nodes i).eval (Sum.elim prior g) (.inr ()) := by
  unfold node nodeWith
  rw [Shared.install_guard]
  exact widthStep_project r i S header rect fits y g (.inr ())

/-- Every geometry output of the native node agrees with the named geometric circuit
on the projected children and the same guessed histogram. -/
theorem node_geometry (z : geo (i.val+1)) :
    (result).eval full (.inl (.inl (.inl z))) = (nodes i).eval (Sum.elim prior g) (.inl z) := by
  unfold node nodeWith
  rw [Shared.install_widths]
  exact widthStep_project r i S header rect fits y g (.inl z)

local notation3 (prettyPrint := false) "pins" => Pin (Cube D) (fun t => (path.pattern t).bins.Bin)
  (path.asPath.depth last high) e.count (fun _ => w) i.val
local notation3 (prettyPrint := false) "pin" => pinEquiv (I := Cube D) (B := fun t => (path.pattern t).bins.Bin)
  (depth := path.asPath.depth last high) (e := e) (fun _ => w) i

/-- On represented child geometry, the native guard accepts exactly the named
program's canonical histogram words in the scheduler's coordinates. -/
theorem node_guard_iff (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (guess : pins → Bool) (rep : ∀ j : Fin k, (fun z : geo i.val => y j (.inl (.inl z))) = (c j).val.words) :
    (result).eval (Sum.elim (fun t : Fin k × child => y t.1 t.2) (guess ∘ pin)) (.inr ()) = true ↔
      ∃ q, guess = (r.program.codec r.fits).word i.val i.isLt c q := by
  rw [node_guard r i S header leaf rect edgeRect fits hm y]
  have h := congrFun (scheduled_eval (nodes i) pin id prior guess) (.inr ())
  have valid := r.correct.valid i.val i.isLt c (fun j z => y j (.inl (.inl z))) guess rep
  change (scheduled (nodes i) pin id).eval (Sum.elim prior guess) (.inr ()) = true ↔ _ at valid
  exact (congrArg (· = true) h.symm).to_iff.trans valid

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeOwnedCellInputs

/-! # Private sparse packet sources at the genuine owned global cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellDispatch TypedTaskBuilder CellPacket CellSparse
open BorderVNP.Packing BorderVNP.Packing.Inherited CompactMachine
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0085 (record_unique)

/-- Logical private input on a sparse owned row. The supplemental records extend
the original typed directory, and the private routine decodes the physical exterior. -/
def logicalCell {Site : Type} (p : Placed Site) (extra : List Record) (field : Field) : CellInput :=
  ⟨BottomReports.appendRows p.directory extra,p.privateWires,field.values⟩

/-- The exact original packet part (before the exterior delimiter) of a supplemented
task. This uses injectivity of the self-delimiting word encoder on the full payload. -/
theorem supplemented_packet {Site : Type} (p : Placed Site) (extra : List Record)
    (l : Supplement.Layout) (geom : ℕ) :
    (Supplement.task l p geom extra).packet = Packet.bits (BottomReports.appendRows p.directory extra) p.privateWires := by
  have encoded := Supplement.payload_eq l p geom extra
  exact (record_unique _ _ _ _ encoded).1

/-- Recover the real compact ordinal for an owned cell, its call row, complete
spliced directory before the exterior delimiter, and the very field read by its
private routine. The predecessor's roster is the native task builder's output. -/
theorem produced_ordinals {Site : Type} {w : ℕ} {pub : Arg → Word w} {m : Memory w}
    (l : CellControlRows.Layout) (src : ℕ → ℕ) (p : ℕ → Placed Site) (geom : ℕ → ℕ)
    (extra : ℕ → List Record) (external : ℕ → Owned)
    (table : OwnerTable pub m ⟨l.team,l.calls,l.cells⟩ (l.owner src))
    {i : ℕ} (hi : i < (Frame.ofMemory pub m).count)
    (mine : readings m ((Frame.ofMemory pub m).address i)=(Frame.ofMemory pub m).team) :
    let original := fun j => (Supplement.Batch.produced l src p geom extra j).typed
    let owned := fun j => external (globalCell l.toLayout src j)
    ∃ j < l.before src l.cells, (original j).callRow=(Frame.ofMemory pub m).address i ∧
      (original j).cell.packet=Packet.bits (logicalCell (p i) (extra i) (external i).field).directory (p i).privateWires ∧
      (owned j).field=(external i).field := by
  intro original owned
  rw [table.frame] at hi mine ⊢
  have h : l.owner src i=l.team := (table.atRow i hi).symm.trans mine
  let j := l.before src i
  have eqn := global_at l.toLayout src hi h
  refine ⟨j,l.before_strict src hi h,?_,?_,?_⟩
  · change l.call (globalCell l.toLayout src j) = i*3+l.calls
    rw [eqn]; simp [TypedTaskBuilder.Layout.call,Nat.mul_comm,Nat.add_comm]
  · change (Supplement.task _ (l.atCell src p (globalCell l.toLayout src j)) _ (extra (globalCell l.toLayout src j))).packet = _
    rw [supplemented_packet,eqn]
    rfl
  · change (external (globalCell l.toLayout src j)).field=_
    rw [eqn]

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeCalibratedWindow

/-! # Residual clock from the calibrated §11 evaluator allowance -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CompactMachine CellMacro.Generator
open BorderVNP.Cube BorderVNP.Cube.Tally ScheduleClock

variable {dim box lanes selectors symbols w k : ℕ}
variable (id : TableEntry dim box lanes selectors symbols → ℕ)
variable (pub : Arg → Word w) (routines : TeamOpcode.Macros w 8) (gen : Fragment IO) (n : ℕ)
variable (s : Bank w) (m : Memory w)
variable (pins : (Fin k → Bool) ≃ Pins.Return pub (install gen n routines) s m)

/-- Use the physical complete allowance, with independent pre- and post-call cube charges.
The remaining arguments are the measured return bounds of the five native phases, at their
actual chronological boundaries. The resulting window feeds the signed product at the
processor's true residual clock. -/
def SignedStageWindow.ofPhaseAllowance
    (used limit core geometry fixed R V entries cells bundles desc decl cables cubeUnits F H
      publicWords powers exterior rectangle reader : ℕ)
    (bound : completeAllowance core geometry fixed R V entries cells bundles desc decl cables cubeUnits
      (2*F) H w publicWords powers exterior (rectangle+reader) ≤ limit) :=
  let c := phaseCharges core geometry fixed R V entries cells bundles desc decl cables cubeUnits F H w
    publicWords powers exterior rectangle reader
  SignedStageWindow.ofCharges id pub routines gen n s m pins used limit c.core c.before c.argumentsCalls c.finish c.reader
    ((sum_le_completeAllowance core geometry fixed R V entries cells bundles desc decl cables cubeUnits F H w
      publicWords powers exterior rectangle reader).trans bound)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end
