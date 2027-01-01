module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0421
public import OAI.Computability.BorderVNP.PlaneProof.S0369
public import OAI.Computability.BorderVNP.PlaneProof.S0414B
public import OAI.Computability.BorderVNP.PlaneProof.S0401
public import OAI.Computability.BorderVNP.PlaneProof.S0420
public import OAI.Computability.BorderVNP.PlaneProof.S0421B
public import OAI.Computability.BorderVNP.PlaneProof.S0333

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryBoxErasure

/-! # Exact support of original-factor erasure in the selected physical history

The public roster starts with empty bodies at the bottom. Its differences from
the full mathematical roster can only occur at the terminal retained row of a
genuine original transmission entry. New paid templates and subdivision holes
are independent of this erasure.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited CellSparse EnrichedOuter Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace Shortening.StaticRows
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] (e : PaidIdentity K D m) (S : SiteSchedule e) (start : ℕ)
variable (number : e.Entry → ℕ)

/-- Any changed terminal row has one specific bottom slot and row-major copy
index. Their chronological displacement is the public compiled port offset. -/
theorem historyRoster_difference
    (full erased : Fin (boundaryShape S start 0).sites → List (List Factor))
    (t : ℕ) (r : Fin (boundaryShape S start t).sites)
    (change : historyRoster S start number full t r ≠ historyRoster S start number erased t r) :
    ∃ (child : Fin ((fan S)^t)) (bottom : Fin (boundaryShape S start 0).sites),
      r.val=flatOffset (compiledOffset S start) t child + bottom.val ∧ full bottom≠erased bottom := by
  induction t with
  | zero => exact ⟨0,r,by simp [flatOffset],change⟩
  | succ t ih =>
    let V := fun j => (before S start t j).sites
    let seeds := fun i : Fin S.rounds => seedCount S start t i.val
    let rect := fun i : Fin S.rounds => (rfl : V (i.val+1) = siteCapacity e (S.fanIn*V i.val) (seeds i))
    let fa := BoxRoster.subdivided (s := boundaryShape S start t) (interiors S)
      (historyRoster S start number full t)
    let fb := BoxRoster.subdivided (s := boundaryShape S start t) (interiors S)
      (historyRoster S start number erased t)
    have diff : BoxRoster.steps e number seeds rect fa S.rounds r ≠ BoxRoster.steps e number seeds rect fb S.rounds r := change
    obtain ⟨inner,subrow,atInner,changed⟩ :=
      BoxRoster.steps_difference e number seeds rect fa fb S.rounds le_rfl r diff
    obtain ⟨prev,subval,hdiff⟩ := BoxRoster.subdivided_difference (interiors S)
      (historyRoster S start number full t) (historyRoster S start number erased t) subrow changed
    obtain ⟨old,first,atOld,baseChange⟩ := ih prev hdiff
    refine ⟨copyIndex (fan S) t (inner,old),first,?_,baseChange⟩
    rw [flatOffset_succ,atInner,subval,atOld,Nat.add_assoc]
    rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule

namespace Diagonal.ExternalSew

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited CellSparse PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.EnrichedOuter RowTrace
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
variable {start T w : ℕ} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ start}
variable (dir : Directory.Layout) {pw : Fin dir.sites → ℕ}
variable (compiled : SelectedSchedule.Compiled pw deep budget cap w)
variable (bottom : Admissible (Boundary.Good (S:=S) (start:=start) (shape:=SelectedSchedule.boundaryShape S start)
  (w:=w) (bits:=pw) budget) 0)
variable (count : dir.entries=(fan S)^T*dir.sites) (order : Fin dir.sites ≃ bottom.val.pack.layout.Site)
variable (initial : ∀ i, bottom.val.pack.layout.attach i=order i)
variable (named : ∀ i, (bottom.val.rows.site (order i)).val=i.val)
variable (q : (packHistory bottom compiled.machine.epoch T).Index)

local notation3 "rootState" => ((packHistory bottom compiled.machine.epoch T).term q).val
local notation3 "entry₀" => (originalDescriptionRows compiled.machine bottom q dir count order).trans (rootState).rows.site

include initial named in
/-- The branch-independent roster with all bottom factor bodies erased agrees
with the full roster at every site outside the authentic original-entry injection. -/
theorem erasedRoster_outside (number : e.Entry → ℕ)
    (initialRoster : Fin (SelectedSchedule.boundaryShape S start 0).sites → List (List Factor))
    (bodies : bottom.val.pack.layout.Site → List (List Factor))
    (base : BoxRoster.Realizes bottom.val.rows.site bodies initialRoster)
    (r : Fin (SelectedSchedule.boundaryShape S start T).sites) (notOriginal : r ∉ Set.range (entry₀)) :
    SelectedSchedule.historyRoster S start number (fun _ => []) T r =
      SelectedSchedule.historyRoster S start number initialRoster T r := by
  by_contra neq
  obtain ⟨bundle,bottomRow,located,changed⟩ := SelectedSchedule.historyRoster_difference e S start number
    initialRoster (fun _ => []) T r (Ne.symm neq)
  have live : bottomRow ∈ Set.range bottom.val.rows.site := by
    by_contra absent
    exact changed (base.hole bottomRow absent)
  obtain ⟨v,atV⟩ := live
  let tile := order.symm v
  let j := (finCongr count).symm (finProdFinEquiv (bundle,tile))
  have tileVal : bottomRow.val=tile.val := by
    rw [←atV]
    simpa only [tile,Equiv.apply_symm_apply] using named tile
  have address : flatOffset (compiledOffset S start) T bundle+tile.val = r.val := by rw [tileVal] at located; exact located.symm
  have pos : 0<(SelectedSchedule.boundaryShape S start T).sites := Nat.zero_lt_of_lt r.isLt
  have eqn := PackedHistoryCircuit.TerminalCells.originalDescription_selector dir compiled bottom count order
    initial named q pos j
  have read := PackedHistoryCircuit.TerminalCells.originalPin_value pos (flatOffset (compiledOffset S start) T)
    (bundle,tile) r address
  refine notOriginal ⟨j,?_⟩
  change (rootState).rows.site (originalDescriptionRows compiled.machine bottom q dir count order j) = r
  rw [←eqn]
  simpa only [j,Equiv.apply_symm_apply] using read

/-- Public box directory selected before any private input, histogram, or final
network placement. Each bottom tile gets an opaque delivery key at its static
compiled site number. Every other row carries only its known paid-template bodies. -/
noncomputable def scheduledBoxes (number : e.Entry → ℕ)
    (pos : 0<(SelectedSchedule.boundaryShape S start T).sites)
    (i : Fin (SelectedSchedule.boundaryShape S start T).sites) : List (CellSparse.Packet.Source.Box (Fin dir.entries)) :=
  let fixedRow := fun j : Fin dir.entries => PackedHistoryCircuit.TerminalCells.originalPins pos
    (flatOffset (compiledOffset S start) T) ((finCongr count) j)
  let known := SelectedSchedule.historyRoster S start number (fun _ => []) T
  (Function.partialInv fixedRow i).elim ((known i).map Sum.inl) fun j => [.inr j]

include initial named in
/-- For every selected branch the static opaque box directory is exactly the
typed schedule identified by its authentic retained-original embedding. -/
theorem scheduledBoxes_eq (number : e.Entry → ℕ) (pos : 0<(SelectedSchedule.boundaryShape S start T).sites) :
    scheduledBoxes dir count number pos = CellPacketGeometry.History.originalBoxes (entry₀)
      (SelectedSchedule.historyRoster S start number (fun _ => []) T) := by
  have key : (fun j : Fin dir.entries => PackedHistoryCircuit.TerminalCells.originalPins pos
      (flatOffset (compiledOffset S start) T) ((finCongr count) j)) = (entry₀) := by
    funext j
    exact PackedHistoryCircuit.TerminalCells.originalDescription_selector dir compiled bottom count order
      initial named q pos j
  funext i
  unfold scheduledBoxes CellPacketGeometry.History.originalBoxes
  rw [key]

include initial named in
/-- Resolution of every original input key and public paid table of the actual
terminal machine, using its bottom realization and single original factor table.
The resulting schedule is fixed before its branch index and private factor values. -/
theorem scheduledBoxes_resolved (rows : ∀ t ht, (compiled.machine t ht).F.SiteRows)
    (number : e.Entry → ℕ) (pos : 0<(SelectedSchedule.boundaryShape S start T).sites)
    (base : Site.Programs bottom.val.pack.layout)
    (initialRoster : Fin (SelectedSchedule.boundaryShape S start 0).sites → List (List Factor))
    (real : BoxRoster.Realizes bottom.val.rows.site (fun v => (base v).program.boxes) initialRoster)
    (fs : Fin dir.entries → List Factor)
    (single : ∀ j, (base ((descriptionOrder bottom.val.pack ((fan S)^T) dir.sites dir.entries count order j).2)).program.boxes = [fs j])
    (i : Fin (SelectedSchedule.boundaryShape S start T).sites) :
    (scheduledBoxes dir count number pos i).map (CellSparse.Packet.Source.factors fs) =
      FinalCell.slots (rootState).rows.site
        (fun v => (compiled.machine.terminalPrivatePrograms rows number bottom base q v).program.boxes) i := by
  rw [scheduledBoxes_eq dir compiled bottom count order initial named q number pos]
  apply originalDescription_resolved compiled.machine rows number bottom base q dir count order _
    (SelectedSchedule.historyRoster S start number initialRoster T) fs _ _ single i
  · exact compiled.historyBoxRoster rows number bottom base initialRoster real T le_rfl q
  · exact erasedRoster_outside dir compiled bottom count order initial named q number initialRoster
      (fun v => (base v).program.boxes) real

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCubeDeclarationRoom

/-! # Capacity of the cube declaration on the calibrated physical layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

/-- The public declaration bound, including its reserved singleton slots, is
at most a fixed multiple of the actual padded volume. -/
theorem declarationCap_le_padded (n d blocks b h s : ℕ) (pos : 0 < h*b) :
    declarationCap n d blocks b h s ≤ (h*s+1)*padded n d blocks (h*b) := by
  have room := RoutingISA.CubeArena.declarationCap_le n d blocks b h s
  have unweighted : blocks*(d^(n+1))^2 ≤ padded n d blocks (h*b) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ pos)
  calc
    _ ≤ _ := room
    _ ≤ padded n d blocks (h*b)*(h*s) + (d^(n+1))^2*(blocks*(h*b)) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ unweighted) _
    _ = _ := by unfold padded; ring

end Cube.Physical

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

universe u

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ}

/-- The uniform block rounding used by the physical packet embedding gives
a polynomial bound on all padded slots and room for every declaration code,
including the exclusive endpoint used by the native word decoder. -/
theorem JointSchedule.eventually_declaration_room {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) d Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let ξ := (s.τ:ℝ)/5
      let symbols := Cube.alphabet s.α n
      ∀ W : ℝ, W ≤ (R*exterior ξ r n : ℕ) →
        let blocks := blocksFor W (cube.h*cube.b) (symbols^(cube.pred+1))
        padded cube.pred symbols blocks (cube.h*cube.b) ≤ 5*(r*n+1)^2 ∧
          declarationCap cube.pred symbols blocks cube.b cube.h cube.width+1 < 2^b.physical.word n := by
  let C := (cube.h*cube.width+1)*5
  filter_upwards [b.eventually_placement cube 0,b.eventually_lengths 0,b.eventually_word_capacity (C+1) 2,
    eventually_ge_atTop 1] with n placement lengths words hn
  intro r R ξ symbols W budget blocks
  let Z := symbols^(cube.pred+1)
  let X := exterior ξ r n*R
  have room := placement.2.2.2.1
  change blocksFor (X:ℝ) (cube.h*cube.b) Z * (cube.h*cube.b) * Z^2 ≤ 5*X at room
  have mono : blocks ≤ blocksFor (X:ℝ) (cube.h*cube.b) Z := by
    apply blocksFor_mono
    simpa only [X,Nat.mul_comm R] using budget
  have pad : padded cube.pred symbols blocks (cube.h*cube.b) ≤ 5*X :=
    (Nat.mul_le_mul_right (Z^2) (Nat.mul_le_mul_right (cube.h*cube.b) mono)).trans room
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have teams : R ≤ n := by
    have upper := lengths.teams.2.trans (Real.rpow_le_rpow_of_exponent_le one
      (by linarith only [s.alpha_small] : 2*(s.α:ℝ) ≤ 1))
    rw [Real.rpow_one] at upper
    exact_mod_cast upper
  have τpos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have lane : TeamScales.width n (1-ξ) ≤ n := by
    have exp : 1-ξ ≤ 1 := by dsimp only [ξ]; linarith only [τpos]
    have upper := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le one exp)
    simpa [TeamScales.width] using upper
  have nn : n ≤ r*n+1 := (Nat.le_mul_of_pos_left n (stretch_one b.ρ n)).trans (Nat.le_succ _)
  have total : X ≤ (r*n+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul ((Nat.mul_le_mul_left r lane).trans (Nat.le_succ _)) (teams.trans nn)
  have bits := pad.trans (Nat.mul_le_mul_left 5 total)
  have cap := (declarationCap_le_padded cube.pred symbols blocks cube.b cube.h cube.width cube.block_pos).trans
    (Nat.mul_le_mul_left _ bits)
  have cap' : declarationCap cube.pred symbols blocks cube.b cube.h cube.width ≤ C*(r*n+1)^2 := by
    simpa only [C,Nat.mul_assoc] using cap
  have positive : 1 ≤ (r*n+1)^2 := Nat.pow_pos (Nat.succ_pos _)
  refine ⟨bits,lt_of_le_of_lt ?_ words.2.2.1⟩
  simpa only [Nat.add_mul,Nat.one_mul] using Nat.add_le_add cap' positive

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACubeSelectedRoom

/-! # A uniform numerical room theorem for the selected native cube arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Physical Filter

/-- Source quantities available before selecting a terminal history. The two
rounded widths are computed by `selected` and never supplied independently. -/
structure Sizes where
  /-- End of the real geometry output. -/
  base : ℕ
  /-- Coordinate alphabet. -/
  symbols : ℕ
  /-- Complete exterior volume allowance, namely the number of teams times the exterior capacity. -/
  traffic : ℕ
  /-- Length-only final cell slots. -/
  cells : ℕ
  /-- Length-only final cable slots. -/
  cables : ℕ
  /-- Emitted literal and shared-row capacity. -/
  maxRows : ℕ
  /-- Actual number of teams. -/
  teams : ℕ
  /-- Host-bank stride. -/
  cellStride : ℕ
  /-- Length-only profile prefix. -/
  profile : ℕ

/-- The exact allocation with the paper's ceiling and its true declaration cap. -/
noncomputable def Sizes.selected (p : Sizes) (n b h K s : ℕ) : Layout :=
  let B := blocksFor (p.traffic:ℝ) (h*b) (p.symbols^(n+1))
  let H := (⟨p.base,p.symbols,n+1,B,p.profile,declarationCap n p.symbols B b h s⟩ :
    CubeHeaderInstall.Inputs)
  ⟨H,n,b,h,K,s,p.cells,p.cables,p.maxRows,p.teams,p.cellStride⟩

/-- A single upper envelope on the eight primitive size numbers of the allocation. -/
def Sizes.Le (p : Sizes) (z : ℕ) : Prop :=
  p.base≤z ∧ p.symbols≤z ∧ p.traffic≤z ∧ p.cells≤z ∧ p.cables≤z ∧ p.maxRows≤z ∧
    p.teams≤z ∧ p.cellStride≤z

/-- One exponent covers every eligible input, independently of the public
allocation, literal contents, team count and realized history. -/
theorem uniform_exponent (n b h K s : ℕ) : ∃ e : ℕ, ∀ (z : ℕ) (p : Sizes), p.Le z →
    (p.selected n b h K s).stop ≤ (z+2)^e := by
  let I := (z : ℕ) × {p : Sizes // p.Le z}
  let z : I → ℕ := Sigma.fst
  let p : I → Sizes := fun i ↦ i.2.val
  have bounded (f : Sizes → ℕ) (H : ∀ i : I, f (p i) ≤ z i) : Poly z (fun i ↦ f (p i)) :=
    ⟨1,fun i ↦ (H i).trans (by simp)⟩
  have real := selected_arena (fun i ↦ (p i).base) (fun i ↦ (p i).symbols) (fun i ↦ (p i).traffic)
    (fun i ↦ (p i).cells) (fun i ↦ (p i).cables) (fun i ↦ (p i).maxRows) (fun i ↦ (p i).teams)
    (fun i ↦ (p i).cellStride) (fun i ↦ (p i).profile) n b h K s
    (bounded _ fun i ↦ i.2.property.1) (bounded _ fun i ↦ i.2.property.2.1)
    (bounded _ fun i ↦ i.2.property.2.2.1) (bounded _ fun i ↦ i.2.property.2.2.2.1)
    (bounded _ fun i ↦ i.2.property.2.2.2.2.1) (bounded _ fun i ↦ i.2.property.2.2.2.2.2.1)
    (bounded _ fun i ↦ i.2.property.2.2.2.2.2.2.1) (bounded _ fun i ↦ i.2.property.2.2.2.2.2.2.2)
  obtain ⟨e,he⟩ := real
  exact ⟨e,fun U P hp ↦ he ⟨U,P,hp⟩⟩

/-- On the diagonal's positive batch sizes, any fixed polynomial envelope on
the true primitive quantities gives room for the whole concrete memory layout.
The cutoff precedes the batch length, public arrays and profile. -/
theorem eventually_selected_word (n b h K s B D E : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ (r : ℕ) (p : Sizes), 1≤r → p.Le (B*(r*t+1)^D) →
      (p.selected n b h K s).stop < 2^((TeamScales.logWidth r t)^(E+2)) := by
  obtain ⟨e,he⟩ := uniform_exponent n b h K s
  filter_upwards [Diagonal.eventually_polynomial_words ((B+2)^e) (D*e) E] with t word
  intro r p hr hp
  let X := (r*t+1)^D
  have pos : 1≤X := Nat.one_le_pow _ _ (by omega)
  have extra : B*X+2≤(B+2)*X := by rw [Nat.add_mul]; omega
  have up := (he _ p hp).trans (Nat.pow_le_pow_left extra e)
  rw [mul_pow] at up
  exact up.trans_lt (by simpa only [X,← pow_mul] using word r hr)

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedProfileClock

/-! # The chosen reader and the reserved geometry circuit on the same team clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Branch Crossing VPVNP BurstRAM TeamScales TeamContraction TeamContraction.ProcessorSlots RoutingISA
open PackedHistoryCircuit.Normalized
open scoped Classical

universe u
variable {D m : ℕ} [NeZero D] {F : Type} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

private theorem eventually_exterior_ticks {ξ : ℝ} (positive : 0 < ξ) (factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, factor*exterior ξ r n ≤ ticks ξ r n := by
  filter_upwards [eventually_rpow_gap (show 1-ξ < 1-ξ/2 by linarith) factor] with n bound
  intro r
  apply Nat.le_floor
  have low := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (1-ξ))
  change ((width n (1-ξ)):ℝ) ≤ _ at low
  simp only [exterior,Nat.cast_mul]
  calc
    _ = (r:ℝ)*((factor:ℝ)*(width n (1-ξ):ℝ)) := by ring
    _ ≤ (r:ℝ)*((factor:ℝ)*(n:ℝ)^(1-ξ)) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg r)

/-- Any fixed share of the team clock pays for the real signed reader boot,
all broadcast comparisons, the full team pin scan and the geometry interpreter.
The measured geometry time includes the reserved, physically lowered gates. -/
theorem JointSchedule.eventually_signed_profile_clock (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (adv : ℕ → ℕ) (poly : PolynomiallyBounded adv) (c k factor : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let W := b.physical.word n
      let R := b.physical.teamsPred n+1
      let T := adv (adviceScale b.σ b.ρ n)
      let ξ := (s.τ:ℝ)/5
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField e aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart R r (b.physical.multBits n) (b.physical.tally n) W (T+6)),
        reader.charge ≤ c*(T+1)^k →
        ∀ (loc : ReaderPlacement W) (f : BroadcastFrame) (frame geometry : ℕ), f.Fits W frame →
          f.processors = r → f.teams = R → f.link = link ξ R n →
          geometry ≤ r*width n (95/100:ℝ) →
          let p := reader.packetAt loc
          factor*(jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*(r*literal s.α n)+1)+geometry)) ≤
            ticks ξ r n := by
  have hα : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have hτ : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have gap : (s.τ:ℝ)/5 < (s.α:ℝ)/3 := by linarith [s.tau_small]
  filter_upwards [b.physical.eventually_nativePackets (G := e) (aux := aux) (q := q) adv poly c k 1,
    eventually_literals_le gap 17,eventually_exterior_ticks (show 0 < (s.τ:ℝ)/5 by positivity) (500*factor),
    eventually_ge_atTop 1] with n packets lits time hn
  intro r W R T ξ l size ord common chart _ _ reader charge loc f frame geometry fit procs teams peer geo p
  have jp := packets chart reader charge loc.valuation loc.entry loc.row loc.column loc.totals loc.extension
  change 1*(p.bits.length+jointBudget p.bits.length W+_+1+_) < r at jp
  have read := f.readTicks_le_exterior fit ξ n (teams ▸ peer)
  rw [procs,teams] at read
  have positive : 0 < link ξ R n := peer ▸ fit.width
  have count : R ≤ width n (1-ξ) := (Nat.div_pos_iff.mp positive).2
  have hr : 1 ≤ r := stretch_one ..
  have xr : r ≤ exterior ξ r n := Nat.le_mul_of_pos_right _ (by have : 1 ≤ R := Nat.succ_pos _; omega)
  have xt : R ≤ exterior ξ r n := count.trans (Nat.le_mul_of_pos_left _ hr)
  have once : 17*(r*literal s.α n) ≤ exterior ξ r n := by rw [← Nat.mul_assoc]; exact lits r
  have wg : width n (95/100:ℝ) ≤ width n (1-ξ) := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ))
      (by dsimp only [ξ]; linarith [s.tau_small,s.alpha_small]))
  have gc : geometry ≤ exterior ξ r n := geo.trans (Nat.mul_le_mul_left r wg)
  have fixed : pinSetup.slots ≤ 100 := by decide
  have bound : jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*(r*literal s.α n)+1)+geometry)
      ≤ 500*exterior ξ r n := by omega
  calc
    _ ≤ factor*(500*exterior ξ r n) := Nat.mul_le_mul_left factor bound
    _ = (500*factor)*exterior ξ r n := by ring
    _ ≤ _ := time r

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportDisjoint

/-! # Separation of chronological writes into the four bundle streams and cell banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Packing.BottomReports

/-- Order of the four stream partitions over this range of original bundles. -/
def bundleOrdered (q e : LocalReportCursor) :=
  e.supplement ≤ q.packed ∧ e.packed ≤ q.refs ∧ e.refs ≤ q.descriptors

private theorem bundle_step_mono (q : LocalReportCursor) (b : ReportBundle) :
    q.supplement ≤ (q.advance b).supplement ∧ q.packed ≤ (q.advance b).packed ∧
      q.refs ≤ (q.advance b).refs ∧ q.descriptors ≤ (q.advance b).descriptors := by
  simp only [LocalReportCursor.advance,ReportCursor.afterBundle]
  omega

private theorem bundle_step_apart (l : ReportLayout) (q : LocalReportCursor) (b : ReportBundle)
    (h : bundleOrdered q (q.advance b)) : (b.writes l q).Pairwise ReportWrite.apart := by
  have len : ((b.rows q).flatMap CellSparse.Packet.record).length=9*b.positions.length+6 := by
    rw [ReportBundle.rows,List.flatMap_append,List.length_append,Writer.Frame.rows_words_length]
    simp [Writer.Frame.zeroRow,CellSparse.Packet.record,CellSparse.Packet.port]
  simp only [bundleOrdered,LocalReportCursor.advance,ReportCursor.afterBundle] at h
  simp only [ReportBundle.writes,operandWrites,List.cons_append,List.nil_append,List.pairwise_cons,
    List.mem_cons,List.not_mem_nil,or_false,List.Pairwise.nil,and_true,forall_eq_or_imp,
    forall_eq,false_implies,implies_true]
  simp only [ReportWrite.apart,ReportBundle.frame,DiagonalTallyOperandArray.Frame.nrows,
    DiagonalTallyOperandArray.Frame.nrefs,List.length_ofFn,TallySidecar.fields_length,len,ReportBundle.useCount] at *
  omega

/-- All bundle output blocks are pairwise disjoint once their actual four terminal
cursors fit before the next physical banks. -/
theorem bundleWrites_pairwise (l : ReportLayout) (bs : List ReportBundle) (q : LocalReportCursor)
    (h : bundleOrdered q (bs.foldl LocalReportCursor.advance q)) :
    (bundleWrites l bs q).Pairwise ReportWrite.apart := by
  induction bs generalizing q with
  | nil => simp [bundleWrites]
  | cons b bs ih =>
    simp only [List.foldl_cons,bundleOrdered] at h
    obtain ⟨p,r,d,a⟩ := bundle_fold_fields bs (q.advance b)
    have mono := bundle_step_mono q b
    rw [bundleWrites,List.pairwise_append]
    refine ⟨bundle_step_apart l q b (by unfold bundleOrdered; omega),
      ih (q.advance b) (by unfold bundleOrdered; omega),?_⟩
    intro s hs t ht
    have x := bundle_write_range b l q s hs
    have y := bundleWrites_range l bs (q.advance b) t ht
    unfold bundleRange ReportWrite.within at x y
    unfold ReportWrite.apart
    omega

/-- Every indexed bank used by this cell lies below the next shared partition. -/
def ReportCell.banksOrdered {l : ReportLayout} (c : ReportCell l) (packed : ℕ) :=
  c.external+c.supplied+c.tailWidth ≤ l.tailWidths ∧ l.tailWidths+c.number+1 ≤ l.supplement ∧
    l.supplement+c.number*l.supplementStride+supplementWords c.bundles ≤ l.counters ∧
    l.counters+2*c.number+2 ≤ packed

/-- The guess interval and supplemental reservation of two genuine distinct cells
are disjoint, along with their width and counter words. -/
def ReportCell.banksApart {l : ReportLayout} (c d : ReportCell l) :=
  (c.external+c.supplied+c.tailWidth ≤ d.external+d.supplied ∨
    d.external+d.supplied+d.tailWidth ≤ c.external+c.supplied) ∧
  (l.supplement+c.number*l.supplementStride+supplementWords c.bundles ≤ l.supplement+d.number*l.supplementStride ∨
    l.supplement+d.number*l.supplementStride+supplementWords d.bundles ≤ l.supplement+c.number*l.supplementStride) ∧
  c.number ≠ d.number

private theorem count_ranges {l : ReportLayout} (c : ReportCell l) (q : ReportCursor)
    (s : ReportWrite) (h : s∈operandWrites (c.countFrame q) .count) :
    s.within q.refs (c.localStart q).refs ∨ s.within q.descriptors (c.localStart q).descriptors := by
  simp only [operandWrites,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> simp [ReportWrite.within,ReportCell.localStart,ReportCursor.afterCounts,
    ReportCell.countFrame,DiagonalTallyOperandArray.Frame.nrows,DiagonalTallyOperandArray.Frame.nrefs]

private theorem final_ranges {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor)
    (s : ReportWrite) (h : s∈c.finalWrites q) :
    s.within (l.counters+2*c.number) (l.counters+2*c.number+2) ∨
    s.within (l.tailWidths+c.number) (l.tailWidths+c.number+1) ∨
    s.within (c.external+c.supplied) (c.external+c.supplied+c.tailWidth) := by
  simp only [ReportCell.finalWrites,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> simp [ReportWrite.within,c.bits_length]

private theorem one_cell_pairwise {l : ReportLayout} (c : ReportCell l) (q : ReportCursor)
    (bounds : c.banksOrdered q.packed)
    (separate : (c.after q).packed ≤ q.refs ∧ (c.after q).refs ≤ q.descriptors) :
    (c.writes q).Pairwise ReportWrite.apart := by
  obtain ⟨p,r,d⟩ := cell_after_fields c q
  have ⟨ep,er,ed,ea⟩ := bundle_fold_fields c.bundles (c.localStart q)
  change (c.localEnd q).supplement=(c.localStart q).supplement+supplementWords c.bundles at ea
  have hp : (c.localEnd q).packed=(c.after q).packed := congrArg ReportCursor.packed (c.global_end q)
  have hr : (c.localEnd q).refs=(c.after q).refs := congrArg ReportCursor.refs (c.global_end q)
  have hd : (c.localEnd q).descriptors=(c.after q).descriptors := congrArg ReportCursor.descriptors (c.global_end q)
  unfold ReportCell.banksOrdered at bounds
  have bp : (bundleWrites l c.bundles (c.localStart q)).Pairwise ReportWrite.apart :=
    bundleWrites_pairwise _ _ _ (by
      change bundleOrdered (c.localStart q) (c.localEnd q)
      simp only [bundleOrdered,hp,hr,ea,ReportCell.localStart,ReportCursor.afterCounts]
      omega)
  have cp : (operandWrites (c.countFrame q) .count).Pairwise ReportWrite.apart := by
    simp [operandWrites,ReportWrite.apart,ReportCell.countFrame,DiagonalTallyOperandArray.Frame.nrefs,
      DiagonalTallyOperandArray.Frame.nrows]
    omega
  have fp : (c.finalWrites (c.localEnd q)).Pairwise ReportWrite.apart := by
    simp [ReportCell.finalWrites,ReportWrite.apart,c.bits_length]
    omega
  simp only [ReportCell.writes,List.pairwise_append]
  refine ⟨⟨cp,bp,?_⟩,fp,?_⟩
  · intro s hs t ht
    have x := count_ranges c q s hs
    have y := bundleWrites_range l c.bundles (c.localStart q) t ht
    change bundleRange (c.localStart q) (c.localEnd q) t at y
    simp only [bundleRange,hp,hr,hd,ea,ReportCell.localStart,ReportCursor.afterCounts,ReportWrite.within] at x y
    unfold ReportWrite.apart
    omega
  · intro s hs t ht
    have y := final_ranges c (c.localEnd q) t ht
    unfold ReportWrite.within at y
    unfold ReportWrite.apart
    rcases List.mem_append.mp hs with h|h
    · have x := count_ranges c q s h
      simp only [ReportWrite.within,ReportCell.localStart,ReportCursor.afterCounts] at x
      omega
    · have x := bundleWrites_range l c.bundles (c.localStart q) s h
      change bundleRange (c.localStart q) (c.localEnd q) s at x
      simp only [bundleRange,hp,hr,hd,ea,ReportCell.localStart,ReportCursor.afterCounts,ReportWrite.within] at x
      omega

/-- The global streams advance monotonically across cells. The four cell-indexed
partitions can be visited in any order with distinct receiving-bank and cell ordinals. -/
theorem cellWrites_pairwise {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (bank : ∀ c∈cs, c.banksOrdered q.packed) (distinct : cs.Pairwise ReportCell.banksApart)
    (ordered : let e := cs.foldl (fun a c => c.after a) q; e.packed ≤ q.refs ∧ e.refs ≤ q.descriptors) :
    (cellWrites cs q).Pairwise ReportWrite.apart := by
  induction cs generalizing q with
  | nil => simp [cellWrites]
  | cons c cs ih =>
    obtain ⟨bc,br⟩ := List.forall_mem_cons.mp bank
    obtain ⟨dc,dr⟩ := List.pairwise_cons.mp distinct
    dsimp only [List.foldl_cons] at ordered
    obtain ⟨p,r,d⟩ := cell_after_fields c q
    obtain ⟨ep,er,ed⟩ := cells_fold_fields cs (c.after q)
    rw [cellWrites,List.pairwise_append]
    refine ⟨one_cell_pairwise c q bc (by omega),ih (c.after q) (fun v hv => ?_) dr (by omega),?_⟩
    · have h := br v hv
      unfold ReportCell.banksOrdered at h ⊢
      omega
    · intro s hs t ht
      have x := cell_write_range c q s hs
      have y := cellWrites_range cs (c.after q) t ht
      unfold ReportCell.banksOrdered at bc
      unfold ReportWrite.apart
      rcases y with y|⟨v,hv,y⟩
      · simp only [cursorRange,cellRange,ReportWrite.within] at x y
        omega
      · have bv := br v hv
        have different := dc v hv
        simp only [ReportCell.banksOrdered,ReportCell.banksApart] at bv different
        simp only [cursorRange,cellRange,ReportWrite.within] at x y
        omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end
