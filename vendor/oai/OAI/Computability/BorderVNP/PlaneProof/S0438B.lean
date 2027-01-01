module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0433B
public import OAI.Computability.BorderVNP.PlaneProof.S0414
public import OAI.Computability.BorderVNP.PlaneProof.S0331
public import OAI.Computability.BorderVNP.PlaneProof.S0421
public import OAI.Computability.BorderVNP.PlaneProof.S0433
public import OAI.Computability.BorderVNP.PlaneProof.S0408
public import OAI.Computability.BorderVNP.PlaneProof.S0393
public import OAI.Computability.BorderVNP.PlaneProof.S0407B
public import OAI.Computability.BorderVNP.PlaneProof.S0413B
public import OAI.Computability.BorderVNP.PlaneProof.S0359

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenPrepBatch

/-! # One shared physical subdivision pass for an entire tuple of saved tapes

The batched width frame publishes the real new endpoint columns. Each
child reads its old widths and tape directly from its own source rectangle
and appends the records compiled from these returned hop fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.PrepBatch

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicEndpoints
open PackedHistoryCircuit WorkWords Subdivision Diagonal.ExternalSew.FieldExport
open VPVNP.VerifierNetwork ParseBatchSort

variable {k w np extra : ℕ} {s : Shape} (T : Format)
    {Old A B : Type} [Fintype Old] [Fintype B]
local notation3 "newS" => (s.subdivide extra).sites
local notation3 "newE" => (s.subdivide extra).edges
local notation3 "X" => Fin k × T.Output Old s.sites w w
local notation3 "Y" => WithWidths (SavedPins B newS newE w) newS w
local notation3 "J" => (Fin k × T.Output Old s.sites w w) ⊕ (Fin k × WithWidths (SavedPins B newS newE w) newS w)
variable (prior : Inputs A s.sites s.edges w w → Old) (ports : WorkWords.Ports np) (fit : (s.subdivide extra).sites ≤ 2^w)

private def oldRead (i : Fin k) (a : Inputs A s.sites s.edges w w) : J := .inl (i,.inl (.inl (prior a)))
private def newRead (i : Fin k) (a : Inputs B newS newE w w) : J := .inr (i,.inl (.inr (.inr a)))

/-- Old site/cable endpoints in this child's own physical source. -/
def oldFields (i : Fin k) : CellAddressCircuit.Fields s.sites s.edges np 1 w 0 w (J ⊕ Bool) := TerminalCells.endpointFields ((Nat.le_add_right s.sites _).trans fit)
  (oldRead (extra := extra) (B := B) T prior i) ports.host ports.width

/-- The new hop and port directory read from this child's width-bearing geometry result. -/
def newFields (i : Fin k) : CellAddressCircuit.Fields newS newE np 1 w 0 w (J ⊕ Bool) := TerminalCells.endpointFields fit
  (newRead (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T i) ports.host ports.width

/-- Both old per-site numerical fields, before updating the work and complete extent. -/
def siteWord (i : Fin k) (b : Bool) (r : Fin s.sites) (j : Fin w) : J ⊕ Bool :=
  .inl (.inl (i,.inl (.inr (r,b,j))))

/-- An actual successor hop's occupancy in the computed child directory. -/
def hopPresent (i : Fin k) (r : Fin newE) : J ⊕ Bool := .inl (.inr (i,.inl (.inl r)))

/-- The previous chronology at one physical child, forwarded directly from its source slots. -/
noncomputable def earlier (i : Fin k) : Frame (J ⊕ Bool) (Pins T.Rows T.Payload w) :=
  Frame.initial fun r => .inl (.inl (i,.inr r))

local notation3 "F0" => oldFields (B := B) T prior ports fit
local notation3 "F1" => newFields (B := B) (Old := Old) T ports fit
local notation3 "words" => siteWord (B := B) (Old := Old) (extra := extra) T
local notation3 "present" => hopPresent (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T
local notation3 "initial" => earlier (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T
local notation3 "Out" => T.append (Format.subdivision s.edges np extra w)

/-- All frozen records at one child in their actual chronological order. -/
noncomputable def leaf (i : Fin k) : Frame (J ⊕ Bool) (Pins (Out).Rows (Out).Payload w) :=
  Gates.completeTape (F0 i) (F1 i) (words i false) (words i true) (present i) (initial i)

/-- Raw budget of this genuine copy's whole record tape, including all earlier owner queries. -/
noncomputable def leafCharge (i : Fin k) : ℕ :=
  lookupCost s.sites (Fintype.card T.Rows) w w +
    ((Gates.inputs (F0 i) (F1 i) (words i false) (words i true) (present i)).size+1+
      Fintype.card (Gates.Row s.edges np extra)*(4500*(w+1)^2))

theorem leaf_size (i : Fin k) : (leaf (B := B) T prior ports fit i).size ≤ leafCharge (B := B) T prior ports fit i := by
  have h := Gates.completeTape_size (s := s) (extra := extra) (F0 i) (F1 i)
    (words i false) (words i true) (present i) (initial i)
  simp only [earlier,Frame.initial_size,Nat.zero_add] at h
  exact h.trans_le (Nat.add_le_add (rekey_size ..) (Gates.frozen_size ..))

variable (pre : Frame (Fin k × WithWidths Old s.sites w) (Fin k × WithWidths (SavedPins B (s.subdivide extra).sites (s.subdivide extra).edges w) (s.subdivide extra).sites w))

/-- Shared raw pins and computed endpoint fields, with one pair of constants for all children. -/
noncomputable def joint : Frame X (J ⊕ Bool) :=
  (constants J).subst ((pre.subst (Frame.initial fun z : Fin k × WithWidths Old s.sites w => ((z.1,Sum.inl z.2) : X))).withInput)

private noncomputable def copies := (exists_parallelFrames (leaf (k := k) (B := B) T prior ports fit)).choose

/-- One width-bearing geometry pass followed by all real children, with the calculated new
geometry and complete tape joined by output wiring. -/
noncomputable def batch : Frame X (Fin k × (Y ⊕ Pins (Out).Rows (Out).Payload w)) :=
  let f := copies (k := k) (B := B) T prior ports fit
  (f.withInput.select (fun z => match z.2 with
    | .inl g => .inl (.inl (.inr (z.1,g)))
    | .inr r => .inr ⟨z.1,r⟩)).subst (joint T pre)

/-- The gate list charges the shared width-bearing pass once, and each original child once. -/
theorem batch_size : (batch T prior ports fit pre).size ≤ pre.size + 3 +
    ∑ i : Fin k, leafCharge (B := B) T prior ports fit i := by
  have hj : (joint T pre).size ≤ pre.size + 2 := by
    simp only [joint,Frame.subst_size,Frame.withInput_size,Frame.initial_size,Nat.zero_add]
    exact Nat.add_le_add_left (constants_size _) _
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin k) _ => leaf_size (B := B) T prior ports fit i)
  have hf := (exists_parallelFrames (leaf (k := k) (B := B) T prior ports fit)).choose_spec.1
  simp only [batch,Frame.subst_size,Frame.select_size,Frame.withInput_size,copies]
  omega

variable (x : Fin k × T.Output Old s.sites w w → Bool)

/-- The shared prepared geometry and widths are exactly those computed by the original pre-frame. -/
theorem batch_geo (i : Fin k) (j : Y) :
    (batch T prior ports fit pre).eval x (i,.inl j) = pre.eval (fun z => x (z.1,.inl z.2)) (i,j) := by
  have sel : (Frame.initial (fun z : Fin k × WithWidths Old s.sites w => (z.1,Sum.inl z.2))).eval x =
      fun z => x (z.1,.inl z.2) := funext (Frame.initial_eval _ _)
  simp only [batch,Frame.subst_eval,Frame.select_eval,Frame.withInput_eval_inl,joint,constants_eval,Sum.elim_inl,
    Frame.withInput_eval_inr,sel]

/-- Each frozen record bit is read from this very child's previous tape and new endpoint computation. -/
theorem batch_tape (i : Fin k) (j : Pins (Out).Rows (Out).Payload w) :
    (batch T prior ports fit pre).eval x (i,.inr j) =
      (leaf (B := B) T prior ports fit i).eval ((joint T pre).eval x) j := by
  simp only [batch,Frame.subst_eval,Frame.select_eval,Frame.withInput_eval_inr,copies]
  exact (exists_parallelFrames (leaf (k := k) (B := B) T prior ports fit)).choose_spec.2 _ i j

end Packing.Inherited.FrozenTape.PrepBatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkSeedFrame

/-! # The joint work, extent and geometry circuit at the grouped seed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.WorkWords Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open Shortening.PreparedBins TeamContraction SelectedSchedule
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 500000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*TeamScales.logWidth r n
local notation "B" => boundary S (d+1)
local notation "O" => Pins S (d+1) B w 0
local notation "size₀" => seedSiteCapacity n r axes d
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "data₀" => AddressCircuit.ProductSlots axes (depth S (d+1) 0+1)
local notation "header" => WorkWords.grouped tiles extent

include plan in
private theorem seedFit : (B 0).sites ≤ 2^w := by
  rw [gridShape_zero]
  exact plan.fits

private abbrev endPin : Shortening.PublicEndpoints.Inputs (AddressCircuit.ProductSlots axes (depth S (d+1) 0+1))
    (B 0).sites (B 0).edges w w → O := fun j => .inr (.inr j)

variable {σ : Type} [Fintype σ] (base : Frame σ (Pins S (d+1) (boundary S (d+1)) (60*TeamScales.logWidth r n) 0))

/-- The physical seed initializer augmented by the two incidence passes for the real
one-copy fine and report padding. It is shared by every private verifier and table. -/
noncomputable def seedWidthFrame : Frame σ (OuterWidthPins S (d+1) B w 0) :=
  BottomPrep.frame (Geo := O) (Data := data₀) (V := (B 0).sites) (E := (B 0).edges)
    («w» := w) (n := tiles) base (endPin (n := n) (r := r) (d := d) S) header (seedFit S plan)
    (fun _ => true) copies (3*size₀) size₀

/-- The explicit cost of the geometric initializer and both width passes. -/
theorem seedWidthFrame_size : (seedWidthFrame S plan base).size ≤ base.size +
    2*Prep.charge (B 0).sites (B 0).edges tiles w :=
  BottomPrep.frame_size (Geo := O) (Data := data₀) (V := (B 0).sites) (E := (B 0).edges)
    («w» := w) (n := tiles) base (endPin (n := n) (r := r) (d := d) S) header (seedFit S plan)
    (fun _ => true) copies (3*size₀) size₀

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkSeedCost

/-! # Sparse gate budget of the repeated bottom work and extent initializer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords.BottomPrep

open Shortening.PublicEndpoints Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork

variable {V E n w : ℕ} {σ Geo Data : Type} [Fintype σ] [Fintype Geo]
    (geom : Frame σ Geo) (read : Inputs Data V E w w → Geo) (ports : Ports n)
    (fits : V ≤ 2^w) (occupied : Fin V → Bool) (copies fine report : ℕ)

/-- Count every gate of the repeated bottom box initializer, including its physical
geometry and both incidence scans, with the one leaf flag charged to the same rectangle. -/
theorem frame_rowWork (tiles L : ℕ) (small : geom.size ≤ 2) (groups : n ≤ V) (cables : E ≤ 2^w)
    (word : w = 60*L) (hL : 1 ≤ L) :
    (frame geom read ports fits occupied copies fine report).size+1 ≤
      rowWork (3+64000*66^3) tiles L 3 ⟨V,E⟩ := by
  have counted := frame_size geom read ports fits occupied copies fine report
  have scan := widthCharge_cubic E groups fits cables word hL
  let s : Shape := ⟨V,E⟩
  have used : V+E+1 ≤ s.volume tiles := by dsimp only [s,Shape.volume]; omega
  have size := Nat.mul_le_mul_right (L^3) (Nat.mul_le_mul_right (66^3) (Nat.mul_le_mul_left 32000 used))
  have base : 1 ≤ s.volume tiles*L^3 := Nat.mul_pos ((by omega : 1 ≤ V+E+1).trans used) (Nat.pow_pos hL)
  calc
    _ ≤ 3+2*(32000*s.volume tiles*66^3*L^3) := by
      have cost := scan.trans size
      omega
    _ ≤ 3*(s.volume tiles*L^3)+2*(32000*s.volume tiles*66^3*L^3) :=
      Nat.add_le_add_right (by omega) _
    _ = _ := by unfold rowWork; dsimp only [s]; ring

end Packing.Inherited.WorkWords.BottomPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNodeSchedule

/-! # Immutable record writers on the selected physical history

Each writer is the same carry, clipped-band, histogram, birth and hook frame
used by the public history semantics. Its inputs are aliases for the selected
source operands, the histogram digits, the saved cable directory and the
child's immutable records.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Epoch Shortening Shortening.PublicCapacity Shortening.StaticRows
open Shortening.PublicDenseReceipt PackedHistoryCircuit PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal TeamScales Filter CellAddressCircuit VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Local gate bound for the immutable writer at a particular scheduled node.
The carry uses its physical child and joined site addresses. The compiled
operand passes are shared by all counts, saved programs and valuations. -/
def NodeWork (hm : 0 < m) (start t : ℕ) (i : Fin S.rounds) (base L C p : ℕ) : Prop :=
  let shape := before S start t i
  let old := shape.parallel S.fanIn
  let V := CoverScale.sites (Cube D) start
  let nSeeds := seedCount S start t i
  let lev := stageLevel S start t (i.val+1)
  let np := portSlots S start t (i.val+1)
  let w := 60*L
  ∀ (I A σ : Type) [Fintype I] [Fintype A] [Fintype σ] (O : Operands I A D old.edges w),
    O.keyBits = operandBits D (S.source.pattern i).bins.Bin lev →
    ∀ (selectPin : O.Pin → σ) (guess : A → Fin e.count → Fin w → σ),
    let pass := selectedPass e O selectPin guess hm
    ∀ (R B : Type) [Fintype R] [Fintype B], Fintype.card R ≤ priorSlots S start base t i →
      ∀ (oldRoom : shape.sites ≤ 2^w) (joinRoom : old.sites ≤ 2^w)
        (childPin : Fin S.fanIn × Pins R B w → σ) (seed : A ≃ Fin nSeeds)
        {cells cells' cellWidth cellWidth' : ℕ} (oldF : Fields old.sites old.edges np cells w cellWidth w σ)
        (newF : Fields (siteCapacity e old.sites nSeeds) (edgeCapacity e old.edges nSeeds) np cells' w cellWidth' w σ)
        (work extent : Fin old.sites → Fin w → σ) (occupied : Fin old.edges → σ)
        (ports : Fin np → Bool) (successor : Fin (edgeCapacity e old.edges nSeeds) → σ),
        (Node.frame e (0,false) hm seed.toEmbedding (carryFrame oldRoom joinRoom childPin)
          oldF newF pass.cut pass.counts work extent occupied ports successor).size ≤ rowWork C V L p old

/-- All immutable record writers satisfy the same rectangle estimate. The
constant and degree precede every input length, processor count and chosen
stage. Earlier row slots include both subdivision and all inner rounds. -/
theorem eventually_frozen_node_work {a x : ℕ} (hm : 0 < m) (s : EpochScales S a x) (C₀ : ℕ) :
    ∃ C p : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      ∀ base : ℕ, base ≤ C₀*physicalRows (bottom (D := D) start) →
      ∀ t < epochs s.τ n, ∀ i : Fin S.rounds, NodeWork S hm start t i base (logWidth r n) C p := by
  let G := passCoefficient e hm
  let p := passDegree e hm
  obtain ⟨H,carry⟩ := eventually_carry_cost S s C₀
  let z := writerWidth S
  let bank := Node.nodeCoefficient e (0,false)
  let factor := sewFactor e (bins S)
  let C := H+2*((bins S+2)*G*z^p)+bank*factor*(z+1)^3
  let exp := max 4 p
  refine ⟨C,exp,?_⟩
  filter_upwards [carry,eventually_ranges S s (fun _ => 0) (fun _ => 0),eventually_ge_atTop 1] with n bound ranges hn
  intro r hr start base hb t ht i
  let shape := before S start t i
  let old := shape.parallel S.fanIn
  let V := CoverScale.sites (Cube D) start
  let nSeeds := seedCount S start t i
  let lev := stageLevel S start t (i.val+1)
  let np := portSlots S start t (i.val+1)
  let L := logWidth r n
  let w := 60*L
  intro I A σ _ _ _ O key selectPin guess pass R B _ _ cardR oldRoom joinRoom childPin seed cells cells' cw cw' oldF newF work extent occupied ports successor
  have rdy := (ranges r hr).2 t ht i
  obtain ⟨hZ,word,sort,terms,after⟩ := writer_ranges S rdy hn hr
  have seedCard : Fintype.card A = nSeeds := (Fintype.card_congr seed).trans (Fintype.card_fin _)
  have source : pass.cut.size+pass.counts.size ≤ (old.edges+nSeeds+1)*G*(z*L)^p := by
    rw [←seedCard]
    exact selectedPass_size e O selectPin guess hm hZ (by rw [key,seedCard]; exact sort) terms
  have carryCost := (carryFrame_size oldRoom joinRoom childPin).trans (bound r hr base hb t ht i _ cardR)
  have portsFit : np ≤ old.sites := by
    change S.fanIn^(i.val+1)*_ ≤ S.fanIn*shape.sites
    rw [pow_succ',Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((ports_fit S start).2 t i)
  let next := old.sew e nSeeds
  have after' : Nat.clog 2 (12*(next.sites+next.edges+1)) ≤ z*L := by
    rw [before_next] at after
    exact after
  have raw := Node.frame_cubic e (0,false) hm seed.toEmbedding (carryFrame oldRoom joinRoom childPin)
    oldF newF pass.cut pass.counts work extent occupied ports successor portsFit ⟨word,word,word,after'⟩
  have hL : 1≤L := by
    rw [show L=Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (by decide : 1≤Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr]))
  have seedSize := (ranges r hr).1 t i
  change nSeeds ≤ V*bins S at seedSize
  have rows : old.edges+nSeeds+1 ≤ (bins S+2)*old.volume V := by
    unfold Shape.volume
    nlinarith only [seedSize,Nat.zero_le ((bins S)*(old.sites+old.edges+1))]
  have sewn : next.sites+next.edges+1 ≤ factor*old.volume V :=
    (show next.sites+next.edges+1 ≤ next.volume V by unfold Shape.volume; omega).trans (Shape.sew_volume e old _ _ _ seedSize)
  have wl : z*L+1 ≤ (z+1)*L := by nlinarith only [hL]
  have scale (j : ℕ) (hj : j ≤ exp) := Nat.pow_le_pow_right hL hj
  have cuts := source.trans (Nat.mul_le_mul_right ((z*L)^p) (Nat.mul_le_mul_right G rows))
  have twice : 2*pass.cut.size+2*pass.counts.size ≤ 2*((bins S+2)*old.volume V*G*(z*L)^p) := by omega
  apply raw.trans
  change _ ≤ C*old.volume V*L^exp
  calc
    _ ≤ H*old.volume V*L^4 + 2*((bins S+2)*old.volume V*G*(z*L)^p) + bank*(factor*old.volume V)*((z+1)*L)^3 := by
      rw [Nat.add_assoc (carryFrame oldRoom joinRoom childPin).size]
      exact Nat.add_le_add (Nat.add_le_add carryCost twice) (Nat.mul_le_mul (Nat.mul_le_mul_left bank sewn) (Nat.pow_le_pow_left wl _))
    _ = H*old.volume V*L^4 + 2*((bins S+2)*G*z^p)*old.volume V*L^p + bank*factor*(z+1)^3*old.volume V*L^3 := by rw [mul_pow]; ring
    _ ≤ H*old.volume V*L^exp + 2*((bins S+2)*G*z^p)*old.volume V*L^exp + bank*factor*(z+1)^3*old.volume V*L^exp := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (scale 4 (le_max_left ..))) (Nat.mul_le_mul_left _ (scale p (le_max_right ..)))) (Nat.mul_le_mul_left _ (scale 3 (by dsimp only [exp]; omega)))
    _ = _ := by dsimp only [C]; ring

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkSelectedPreCost

/-! # Charging the actual grouped exterior directories and inherited subdivision gates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity Packing Packing.Inherited
open Packing.Inherited.WorkWords EnrichedOuter TeamScales
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m np : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
variable {start : ℕ}

/-- The extra subdivision gates beyond the shared geometric compiler, as a polynomial
of its address length times the original epoch rectangle. -/
noncomputable def widthPreFactor := 1+fan S*32000*66^3*(2*interiors S+1)

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {T n r : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (C : Compiled bits deep budget cap (60*logWidth r n))

/-- A single copy of the original geometric pre-frame and the additional physical gates
of all of its children's work and extent directories, on the real selected rectangles. -/
theorem Compiled.widthPre_rowWork (p : WorkWords.Ports np) (base : np ≤ CoverScale.sites (Cube D) start)
    {t : ℕ} (ht : t<T) {den cut : Fin S.rounds → ℕ}
    (ranges : ∀ i : Fin S.rounds, Ranges S r n start t i (den i) (cut i)) (hL : 1 ≤ logWidth r n) :
    let A := C.atLevel t ht
    let shape := boundaryShape S start t
    (A.widthPre rfl (p.outer S start t) (boundary_fits S ranges).1).size ≤
      A.pre.size + rowWork (widthPreFactor S) (CoverScale.sites (Cube D) start) (logWidth r n) 3 shape := by
  intro A shape
  let next := before S start t 0
  let V := CoverScale.sites (Cube D) start
  let L := logWidth r n
  let w := 60*L
  let first : Fin S.rounds := ⟨0,S.rounds_pos⟩
  have fitE : next.edges ≤ 2^w :=
    (Nat.le_mul_of_pos_left _ S.positiveFanIn).trans (ranges first).words.2.2.2.2.1
  have ports : portCapacity S np t ≤ next.sites := widthPorts_le S base t 0
  have cost := widthCharge_cubic next.edges ports (boundary_fits S ranges).1 fitE rfl hL
  have raw := A.widthPre_size rfl (p.outer S start t) (boundary_fits S ranges).1
  rw [Nat.add_assoc] at raw
  have rows : next.sites+next.edges+1 ≤ (2*interiors S+1)*shape.volume V := by
    apply LE.le.trans (b := next.volume V)
    · dsimp only [Shape.volume]; omega
    · exact shape.subdivide_volume (interiors S) V
  have bump : 1 ≤ shape.volume V * L^3 := by
    have volume : 1 ≤ shape.volume V := by dsimp only [Shape.volume]; omega
    exact Nat.mul_pos volume (Nat.pow_pos hL)
  apply raw.trans
  apply Nat.add_le_add_left
  apply (Nat.add_le_add bump (Nat.mul_le_mul_left (fan S) cost)).trans
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left (fan S) (Nat.mul_le_mul_right (L^3)
    (Nat.mul_le_mul_right (66^3) (Nat.mul_le_mul_left 32000 rows)))) _).trans_eq
  unfold rowWork widthPreFactor
  dsimp only [V,L]
  ring

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSignedSeedDecay

/-! # Decay of the actual signed verifier grid at the selected batch length -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch Shortening Packing PhysicalEpochs DeckGrid GridPlacement
open Diagonal.ExternalSew TeamContraction PreparedBins TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n d : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (copies : ℕ)
local notation "axes" => Fintype.card (Cube D)
local notation "N" => seedBundle G axes d order pos copies

/-- The signed seed's active directions are precisely the channels between distinct cells. -/
theorem seed_exactCrossings (table : (N).Tables K) : (seedRoutes S G d order pos copies table).ExactCrossings := by
  intro c
  rw [seed_origin,seed_origin]
  let coord := GridShape.coordinate (d := d+1) (factorEnum D).symm
  constructor
  · intro h eq
    exact (of_decide_eq_true h) (coord.injective eq)
  · intro h
    exact decide_eq_true fun eq => h (congrArg coord eq)

/-- Initial potential per verifier copy, computed on the signed seed's own stored route. -/
theorem seed_initialPotential {τ : ℝ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hc : 0 < copies) (hτ : 0 ≤ τ)
    (site : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*(n:ℝ)^(9/10:ℝ))
    (parse : (batchVolume n r:ℝ) ≤ volume τ r n) (table : (N).Tables K) :
    (seedRoutes S G d order pos copies table).potential S.weight / copies ≤
      ((1+2*S.weight)*Fintype.card (Direction axes)*(96*(4*axes+1)+1):ℝ) *
        volume τ r n*(logWidth r n:ℝ)^3 := by
  let V := CoverScale.sites (Cube D) (d+1)
  let H := seedChannelWidth n r axes d
  let J := Fintype.card (Direction axes)
  have h := (seedGeometry G d order pos copies).potential_le_of_reduction (factorEnum D).symm table
    (seedRoutes S G d order pos copies table) (seed_origin S G d order pos copies table) S.weight_pos.le
    (W := copies*H) (fun _ => le_rfl)
  have vq : CoverScale.sites (Fin axes) (d+1) = V := by
    simp only [V,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  have site' : (CoverScale.sites (Fin axes) (d+1):ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) := by rw [vq]; exact site
  have raw := grid_width_budget (q := axes) (Fin axes) hn hr hτ site' parse
  have width : (V:ℝ)*H ≤ (96*(4*axes+1)+1:ℝ)*volume τ r n*(logWidth r n:ℝ)^3 := by
    rw [← vq]
    simpa only [H,seedChannelWidth,GridHosts.tileCount,CoverScale.sites,GridPlacement.cableWidth,← Nat.card_eq_fintype_card] using raw
  apply (div_le_iff₀ (by exact_mod_cast hc : 0 < (copies:ℝ))).mpr
  apply h.trans
  rw [Nat.cast_mul]
  have hw : 0 ≤ 1+2*S.weight := by linarith [S.weight_pos]
  have total := mul_le_mul_of_nonneg_left width (mul_nonneg (mul_nonneg hw (Nat.cast_nonneg J)) (Nat.cast_nonneg copies))
  change (1+2*S.weight)*V*J*(copies*H) ≤ ((1+2*S.weight)*J*_) * _ * _ * copies
  linarith only [total]

private theorem log_cube_le {τ : ℝ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (parse : (batchVolume n r:ℝ) ≤ volume τ r n) : (logWidth r n:ℝ)^3 ≤ (n:ℝ)^(τ/20) := by
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  have rpos : 0 < (r:ℝ) := by exact_mod_cast hr
  apply le_of_mul_le_mul_left _ (mul_pos rpos npos)
  calc
    (r:ℝ)*n*(logWidth r n:ℝ)^3 ≤ (batchVolume n r:ℝ) := by
      have budget : r*n*logWidth r n^3 ≤ batchVolume n r := by
        rw [PublicCapacity.public_logWidth]
        unfold batchVolume
        rw [Nat.mul_comm r n]
        exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide)) (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
      exact_mod_cast budget
    _ ≤ (r:ℝ)*n*(n:ℝ)^(τ/20) := by simpa only [volume,Real.rpow_add npos,Real.rpow_one,mul_assoc] using parse

/-- The original parse-volume fit already controls the cubic logarithm from the grid routing.
Thus every batch with that fit shares the signed width threshold, including a previously chosen
stretched sequence of batches. -/
theorem eventually_seed_decay {τ : ℝ} (hτ : 0 < τ) (small : τ < 1/2) (A B δ : ℝ)
    (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (batchVolume n r:ℝ) ≤ volume τ r n →
      A*volume τ r n*(logWidth r n:ℝ)^3 / 2^epochs τ n + 2*B*r*(n:ℝ)^(9/10:ℝ) ≤
        δ*exterior (τ/5) r n := by
  have hex : 0 < 1-τ/5 := by linarith
  have part := eventually_le_rounded_width (show (1+τ/20+τ/20)+(-τ) < 1-τ/5 by linarith)
    hex (show 0 < δ/2 by positivity) (2*A)
  have sites := eventually_le_rounded_width (show 9/10 < 1-τ/5 by linarith)
    hex (show 0 < δ/2 by positivity) (2*B)
  filter_upwards [part,sites,eventually_ge_atTop 1] with n first second hn
  intro r hr parse
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  have charged : A*volume τ r n*(logWidth r n:ℝ)^3 / 2^epochs τ n ≤ (r:ℝ)*(δ/2*width n (1-τ/5)) := by
    calc
      _ = (A*volume τ r n*(logWidth r n:ℝ)^3)*(1/2^epochs τ n) := by ring
      _ ≤ (A*((r:ℝ)*(n:ℝ)^(1+τ/20))*(n:ℝ)^(τ/20))*(2*(n:ℝ)^(-τ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (log_cube_le hn hr parse) (by unfold volume; positivity))
          (VPVNP.Compression.inv_two_pow_blockCount τ hn) (by positivity) (by positivity)
      _ = (r:ℝ)*((2*A)*(n:ℝ)^((1+τ/20+τ/20)+(-τ))) := by
        rw [Real.rpow_add npos (1+τ/20+τ/20) (-τ),Real.rpow_add npos (1+τ/20) (τ/20)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left first (Nat.cast_nonneg _)
  have rest := mul_le_mul_of_nonneg_left second (Nat.cast_nonneg r : 0 ≤ (r:ℝ))
  simp only [exterior,Nat.cast_mul]
  linarith only [charged,rest]

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end
