module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0309
public import OAI.Computability.BorderVNP.PlaneProof.S0366
public import OAI.Computability.BorderVNP.PlaneProof.S0157
public import OAI.Computability.BorderVNP.PlaneProof.S0339
public import OAI.Computability.BorderVNP.PlaneProof.S0319
public import OAI.Computability.BorderVNP.PlaneProof.S0111
public import OAI.Computability.BorderVNP.PlaneProof.S0212
public import OAI.Computability.BorderVNP.PlaneProof.S0330
public import OAI.Computability.BorderVNP.PlaneProof.S0298
public import OAI.Computability.BorderVNP.PlaneProof.S0349
public import OAI.Computability.BorderVNP.PlaneProof.S0259
public import OAI.Computability.BorderVNP.PlaneProof.S0311
public import OAI.Computability.BorderVNP.PlaneProof.S0367
public import OAI.Computability.BorderVNP.PlaneProof.S0357
public import OAI.Computability.BorderVNP.PlaneProof.S0281
public import OAI.Computability.BorderVNP.PlaneProof.S0269
public import OAI.Computability.BorderVNP.PlaneProof.S0271
public import OAI.Computability.BorderVNP.PlaneProof.S0302
public import OAI.Computability.BorderVNP.PlaneProof.S0341

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSewnTape

/-! # The exact substituted parse row on the attained dense histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.SewnTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Packing.PhysicalEpochs Cover TeamContraction
open ExternalSew ExternalSew.GridHosts VPVNP
open scoped BigOperators Classical

set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} (U : Factory.Dense.Programs S)
    {R r pins link k axes gridDepth a regs w ec width s copies T start : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)

/-- The actual registered handoff/sorter wiring with the chosen program and site literals. -/
abbrev wiring (pins : ℕ) := tapeWiring p free
  (Wires.ownerSlots (r := r) (k := regs) (w := w) (e := ec) (W := width)) pins link (k+1) fit

/-- Row-major enumeration of the original batches after these packing stages. -/
noncomputable local instance batchFinite {j : ℕ} :
    Fintype (Port (Factory.ofDenseSchedule U).fan (Fin copies × Unit) j) :=
  Replay.batchFinite (Factory.ofDenseSchedule U).fan (Fin copies × Unit) j

variable (deep : (Factory.ofDenseSchedule U).floor+1+(Factory.ofDenseSchedule U).drop*T ≤ start) (count : (Factory.ofDenseSchedule U).fan^T*copies = R+1)
    (bottom : (Factory.ofDenseSchedule U).State (fun _ : Fin (tileCount axes gridDepth) => copies*(inputBlockWidth r (k+1) axes gridDepth)) start 0)
    (installed : bottom.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => (inputBlockWidth r (k+1) axes gridDepth)) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < (inputBlockWidth r (k+1) axes gridDepth))

/-- Cast the actual zero-literal conditioned table to the public bottom
state selected by the site compiler. -/
noncomputable def base (z : Fin copies → W.Hidden position) :
    Tracked (Fin copies × Unit) (PairedParameters k s) Gadget (Nat.clog 2 (r*(2*k+1)+1)) bottom.pack.layout :=
  (W.bundle position copies z).castLayout installed.symm

/-- The compressed physical network, sewn at its retained exterior hosts.
It depends only on the public history and the original port layout. -/
noncomputable def network (q : ((Factory.ofDenseSchedule U).histories deep bottom T).Index) :
    Network D (FreeBlock R (tileCount axes gridDepth)) (fun _ => inputBlockWidth r (k+1) axes gridDepth) :=
  let L := (flattenPack T (((Factory.ofDenseSchedule U).histories deep bottom T).term q).pack).layout
  let keep := (Retains.parallel (fun _ : Fin ((Factory.ofDenseSchedule U).fan^T) =>
    Retains.ofEq installed.symm)).trans (denseOuterHosts U deep bottom q)
  let h := blockHosts (wiring p fit free pins) axes gridDepth order position
    ((Factory.ofDenseSchedule U).fan^T) copies count L keep
  h.bundle.layout.packExternal (fun _ : FreeBlock R (tileCount axes gridDepth) =>
    inputBlockWidth r (k+1) axes gridDepth) h.groupOwner

/-- The precise tagged tables after all normalized epochs, carrying the
fine-route private choices and the matched physical exterior wires. -/
noncomputable def tags (q : ((Factory.ofDenseSchedule U).histories deep bottom T).Index)
    (z : Fin ((Factory.ofDenseSchedule U).fan^T) → Fin copies → W.Hidden position) :
    Tracked (Port (Factory.ofDenseSchedule U).fan (Fin copies × Unit) T) (PairedParameters k s) Gadget
      (Nat.clog 2 (r*(2*k+1)+1)) (network U p fit position free deep count bottom installed q) :=
  denseSewnTerm U (wiring p fit free pins) axes gridDepth order position deep count bottom installed y hy pos
    (base U p fit W position bottom installed) hg q z

/-- These fully compressed and sewn terms compute the original formal
substitution on the actual installed program literals and each actual pin.
The finite scalar specialization is applied only after the whole geometry
and original fine-route assignments have been fixed. -/
theorem substituted_eq (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (pin : Fin pins → Bool) (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => (inputBlockWidth r (k+1) axes gridDepth)))
    (delivered : ∀ z, let a := freeLane hg (gridRoom (wiring p fit free pins) Fintype.card_pos) z
      bank a.1 a.2 = freeBits (wiring p fit free pins) pin z) :
    substituted E k s (wiring p fit free pins).slot pin = ∑ q : ((Factory.ofDenseSchedule U).histories deep bottom T).Index,
      ∑ z : Fin ((Factory.ofDenseSchedule U).fan^T) → Fin copies → W.Hidden position,
        ((tags U p fit W position free deep count bottom installed y hy pos hg q z).valued values).tensor bank := by
  have eqv := W.tape_bottom (Factory.ofDenseSchedule U) count p fit position values free pin
  refine eqv.trans (Eq.trans ?_ (sum_dense_sewn U (wiring p fit free pins) axes gridDepth order position deep count
    bottom installed y hy pos (base U p fit W position bottom installed) values lookup hg pin bank delivered))
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro z _
  exact (Tracked.castLayout_tensor installed.symm (W.bundle position copies z) values _).symm

end Diagonal.CellEntries.SewnTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalEpochScales

/-! # Choosing the two epoch exponents for the calibrated public schedule

The record multiplier, cover loss, copy multiplicity, and sparse row multiplier
come from the same finite schedule. The choices accommodate any further fixed
growth factor of the public program before any input length is supplied.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing PackedHistoryCircuit.Normalized Packing Cover Epoch
open scoped Classical

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}

/-- The number of source copies combined by the complete epoch. -/
def epochCopies (S : SiteSchedule e) := S.fanIn ^ S.rounds

/-- The multiplicative loss of tile count from the actual congruence drop. -/
def epochCoverLoss (S : SiteSchedule e) := CoverScale.factor (Cube D) ^ S.drop

/-- The row expansion including subdivision stripes and all seed rectangles. -/
noncomputable def epochRowFactor (S : SiteSchedule e) :=
  Shortening.PublicCapacity.epochFactor e S.fanIn S.rounds ⌈S.budget / S.radius⌉₊
    (Finset.univ.sup fun i => Fintype.card (S.source.pattern i).bins.Bin)

/-- The product inside the logarithm in (7.1), enlarged to cover the public
rectangular arrays and an additional fixed program multiplier. -/
noncomputable def epochGrowth (S : SiteSchedule e) (extra : ℕ) :=
  max (2 * epochCopies S * epochCoverLoss S * (1+S.recordFactor))
    (max (epochRowFactor S) (max (S.bankRecordFactor+1) (extra+1)))

theorem epochCopies_pos (S : SiteSchedule e) : 1 ≤ epochCopies S :=
  Nat.one_le_pow _ _ S.positiveFanIn

theorem epochCoverLoss_pos (S : SiteSchedule e) : 1 ≤ epochCoverLoss S :=
  Nat.one_le_pow _ _ (CoverScale.one_lt_factor (Cube D)).le

theorem epochGrowth_bounds (S : SiteSchedule e) (extra : ℕ) :
    1 ≤ epochGrowth S extra ∧ epochCopies S ≤ epochGrowth S extra ∧
    epochCoverLoss S ≤ epochGrowth S extra ∧ S.recordFactor ≤ epochGrowth S extra ∧
    epochRowFactor S ≤ epochGrowth S extra ∧ extra ≤ epochGrowth S extra := by
  have hc := epochCopies_pos S
  have hq := epochCoverLoss_pos S
  have h1 : epochCopies S ≤ 2 * epochCopies S * epochCoverLoss S :=
    (show epochCopies S ≤ 2*epochCopies S by omega).trans (Nat.le_mul_of_pos_right _ hq)
  have h2 : epochCoverLoss S ≤ 2 * epochCopies S * epochCoverLoss S :=
    Nat.le_mul_of_pos_left _ (by omega)
  let M := 2 * epochCopies S * epochCoverLoss S * (1+S.recordFactor)
  have h3 : 2 * epochCopies S * epochCoverLoss S ≤ M :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h4 : 1+S.recordFactor ≤ M := Nat.le_mul_of_pos_left _ (by omega)
  have h5 : M ≤ epochGrowth S extra := le_max_left ..
  have h6 : max (epochRowFactor S) (max (S.bankRecordFactor+1) (extra+1)) ≤ epochGrowth S extra := le_max_right ..
  omega

/-- Conditions on the rational parameters picked before the stretch exponents. -/
structure EpochScales (S : SiteSchedule e) (a extra : ℕ) where
  /-- Exponent of the initial pack multiplicity. -/
  α : ℚ
  /-- Epoch rate per binary logarithm of processor length. -/
  τ : ℚ
  alpha_pos : 0 < α
  alpha_cube : (α : ℝ) * a < 1 / 10^6
  alpha_small : (α : ℝ) < 1/1000
  tau_pos : 0 < τ
  tau_small : (τ : ℝ) < α/100
  growth : (τ : ℝ) * Real.logb 2 (epochGrowth S extra) < α/10

/-- All growth factors are chosen from the calibrated schedule before the
rational parameters. The cube dimension can be any previously chosen positive integer. -/
theorem exists_epochScales (S : SiteSchedule e) (a extra : ℕ) (ha : 1 ≤ a) :
    Nonempty (EpochScales S a extra) := by
  have hG : 1 ≤ (epochGrowth S extra : ℝ) := by exact_mod_cast (epochGrowth_bounds S extra).1
  obtain ⟨α,τ,ha0,ha1,ht0,ht1,hg⟩ := TeamScales.exists_epoch_scales a ha hG
  have harp : 0 < (α : ℝ) := by exact_mod_cast ha0
  have ar : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have ax : (α : ℝ) < (1/10)/(10^5*(a:ℝ)) := by
    have lifted := (Rat.cast_lt (K := ℝ)).mpr ha1
    push_cast at lifted
    exact lifted
  have ax' := (lt_div_iff₀ (show 0 < 10^5*(a:ℝ) by positivity)).mp ax
  have cube : (α : ℝ)*a < 1/10^6 := by linarith
  have small := mul_le_mul_of_nonneg_left ar harp.le
  exact ⟨⟨α,τ,ha0,cube,by linarith,ht0,by exact_mod_cast ht1,hg⟩⟩

/-- The same saving applies to every fixed positive subfactor of (7.1). -/
theorem EpochScales.rate {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra)
    {c : ℕ} (hc : 1 ≤ c) (bound : c ≤ epochGrowth S extra) :
    (s.τ : ℝ)*Real.logb 2 c ≤ (s.α : ℝ)/10 := by
  have hτ : 0 ≤ (s.τ : ℝ) := by exact_mod_cast s.tau_pos.le
  have hlog := Real.logb_le_logb_of_le (by norm_num : 1 < (2:ℝ))
    (by exact_mod_cast (zero_lt_one.trans_le hc) : 0 < (c:ℝ))
    (by exact_mod_cast bound : (c:ℝ) ≤ epochGrowth S extra)
  exact (mul_le_mul_of_nonneg_left hlog hτ).trans s.growth.le

/-- The enlarged private descriptors carried by the dense bank construction
use the same saving as the original public records. -/
theorem EpochScales.bank_rate {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra) :
    (s.τ:ℝ)*Real.logb 2 (S.bankRecordFactor+1 : ℕ) ≤ (s.α:ℝ)/10 := by
  apply s.rate (by omega)
  exact (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportBundleLoop

/-! # Scanning every retained bundle of an owned cell, including empty sections -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA

/-- Chronological memory images from the true ordered bundle section. -/
def bundleImages (l : ReportLayout) : List ReportBundle → LocalReportCursor → (ℕ → ℕ) → ℕ → ℕ
  | [],_,m => m
  | b::bs,q,m => bundleImages l bs (q.advance b) (b.image l q m)

/-- Necessary physical input ranges, stated on the explicit numeric write images. -/
def bundleInputs (w : ℕ) (l : ReportLayout) (description : ℕ) :
    List ReportBundle → LocalReportCursor → ℕ → (ℕ → ℕ) → Prop
  | [],_,_,_ => True
  | b::bs,q,p,m => b.Input (w := w) l q p description m ∧
    bundleInputs w l description bs (q.advance b) (p+6) (b.image l q m)

/-- The actual sparse loop visits each original description once and each of its
marked copies once, in the native order. -/
def bundleTicks (l : ReportLayout) : List ReportBundle → LocalReportCursor → ℕ
  | [],_ => 1
  | b::bs,q => 1+b.cost l q+bundleTicks l bs (q.advance b)

/-- Fixed compiled loop for the half-open range named by the six-word cell header. -/
theorem bundleLoop_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : ReportLayout) (description : ℕ) (bs : List ReportBundle) (q : LocalReportCursor)
    (p : ℕ) (s : Bank w) (m : Memory w)
    (ready : q.ready l p (p+6*bs.length) (readings s))
    (input : bundleInputs w l description bs q p (readings m)) :
    ∃ es t mt, Runs pub mac (.whileLt 5 6 bundleReports) s m es t mt ∧
      traceCost es ≤ bundleTicks l bs q ∧
      (bs.foldl LocalReportCursor.advance q).ready l (p+6*bs.length) (p+6*bs.length) (readings t) ∧
      readings mt=bundleImages l bs q (readings m) := by
  induction bs generalizing q p s m with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero,List.foldl_nil,bundleTicks,bundleImages] at ready ⊢
    have endLoop : ¬s 5<s 6 := by
      change ¬readings s 5<readings s 6
      rw [ready.2.2.1,ready.2.2.2.1]; omega
    exact ⟨_,s,m,.whileDone endLoop,by simp [traceCost,tick,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra],
      ready,rfl⟩
  | cons b bs ih =>
    have tailEnd : p+6*(b::bs).length=(p+6)+6*bs.length := by simp; omega
    have guard : s 5<s 6 := by
      change readings s 5<readings s 6
      rw [ready.2.2.1,ready.2.2.2.1,tailEnd]; omega
    obtain ⟨a,t,mt,r₁,c₁,h₁,m₁⟩ := b.runs l q p _ description pub mac s m ready input.1
    rw [tailEnd] at h₁
    obtain ⟨e,u,mu,r₂,c₂,h₂,m₂⟩ := ih (q.advance b) (p+6) t mt h₁ (m₁ ▸ input.2)
    have r := Runs.whileStep guard r₁ r₂
    refine ⟨_,u,mu,r,?_,?_,?_⟩
    · change 1+traceCost (a++e) ≤ 1+b.cost l q+bundleTicks l bs (q.advance b)
      rw [show traceCost (a++e)=traceCost a+traceCost e from VPVNP.RAMBuckets.cost_append ..]; omega
    · simpa only [List.foldl_cons,tailEnd] using h₂
    · rw [m₂,m₁,bundleImages]

/-- The global descriptor cursors are the ones used in the exact operand list. -/
theorem local_fold_global (bs : List ReportBundle) (q : LocalReportCursor) :
    (bs.foldl LocalReportCursor.advance q).toReportCursor =
      bs.foldl ReportCursor.afterBundle q.toReportCursor := by
  induction bs generalizing q with
  | nil => rfl
  | cons b bs ih => exact ih (q.advance b)

/-- Only actual marked copies consume the compact use tail. -/
theorem local_fold_external (bs : List ReportBundle) (q : LocalReportCursor) :
    (bs.foldl LocalReportCursor.advance q).external=q.external+(bs.map ReportBundle.useCount).sum := by
  induction bs generalizing q with
  | nil => simp
  | cons b bs ih => simp [List.foldl_cons,ih,LocalReportCursor.advance,Nat.add_assoc]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSchedulePrivateBudget

/-! # The complete private cell evaluation within the common machine window

The input contains the original table directory and exterior assignment. Its
measured native execution fits the two physical limits and sums to the true
cell weight. The same choice of batch exponent admits the field installations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales CellSparse RoutingISA CompactMachine
open scoped BigOperators
universe u

/-- The complete finite typed cell driver at this batch and processor length,
from original-format and scalar-width bounds on the supplied directory. -/
def PrivateCellBudgetAt (A T B j H R k n r : ℕ) : Prop :=
  ∀ M E w U : ℕ, M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
    ∀ c : CellInput, c.external.length ≤ E → c.directory.StaticBounds A M →
    c.directory.CompactFields c.privateWires (4*(M+E+1)^3) →
    c.directory.records.length ≤ 4*(M+E+1)^3 → c.directory.reportedCounts.length ≤ 4*(M+E+1)^3 →
    Packet.storedMass c.directory ≤ A*(M+1)^2 → Packet.RawFields c.directory c.privateWires U →
    U.size+1 ≤ B*(logWidth r n+1)^j → (∀ rec ∈ c.directory.records, (Packet.record rec).length ≤ H) →
    (∀ fs ∈ c.directory.boxes, ∀ f ∈ fs, f.TableBound T) →
    (∀ bs ∈ c.directory.reportedCounts, bs.length ≤ R*(logWidth r n+1)^k) → c.directory.ProfileWidths →
    (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)).length ≤ width n (1/2) ∧
    TypedBatch.cellClock w c ≤ n^25 ∧
      ∑ o ∈ choices TypedBatch.cellDriver n (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)),
        o.2.value = c.weight

/-- Choose the batch exponent once for all four machine bounds and the real
signed private cell contraction. Only the fixed input-format constants precede it. -/
theorem exists_machineBudget_with_private {α τ : ℝ} (hα : 0 < α) (ha : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) (E d A T B j H R k : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ MachineBudget.{u} α τ E d A B j ω ∧
      AdmissibleRange ω (PrivateCellBudgetAt A T B j H R k) := by
  obtain ⟨v,hv,machine⟩ := exists_machineBudget.{u} hα ha hτ ht E d A B j
  obtain ⟨w,hw,privateCell⟩ := TypedBatch.eventually_private_cell A T B j H R k
  have cell : AdmissibleRange w (PrivateCellBudgetAt A T B j H R k) := by
    filter_upwards [privateCell] with n check
    intro r hr room M E' word U hm he hword hlen
    exact check r M E' word U hr room hm he hword hlen
  exact ⟨min v w,lt_min hv hw,machine.shrink (min_le_left ..),cell.shrink (min_le_right ..)⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalEnrichedTerminal

/-! # The complete cross-field tagged sum on the actual enriched geometry machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedOuterReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open scoped BigOperators Classical BorderVNP.Epoch.Cube
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0298 (move sum_move)
attribute [local instance] portFintype

universe u

variable {D m exp start T : ℕ} [NeZero D] {K E Team Param Gadget Hidden P : Type}
  [Field K] [Field E] [Fintype Team] [Fintype Param] [Fintype P] {bits : P → ℕ}
  {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e}
  {shape : ℕ → Shape} {W : ℕ → Type} [∀ j, Fintype (W j)] {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)]
  {w : ℕ → ℕ → ℕ} {good : ∀ j, EnrichedOuter.State S start P bits shape W j → Prop}
  {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{0,u} deep good V w)

/-- Enumerate the nested row-major team labels in this public epoch. -/
noncomputable local instance {n : ℕ} : Fintype (Port (fan S) Team n) := Replay.batchFinite (fan S) Team n

variable (y : e.Entry → E)
  (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
    MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
  (pos : e.Entry → Gadget)

/-- Tag exactly the active full-state machine branches. The dormant levels use
the same empty choice type as the genuine physical geometry program. -/
noncomputable def advance (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget) :
    Outer.Advance (Team := Team) (Param := Param) (Gadget := Gadget) (b := exp)
      (fun _ (a : Admissible good _) => a.val.pack.layout) M.epoch := by
  intro n c tagged
  let f := fun a : Admissible good (n+1) => Tracked (Port (fan S) Team (n+1)) Param Gadget exp a.val.pack.layout
  by_cases hn : n < T
  · exact move (V := f) (dite_eq_left hn : M.epoch n c = _).symm (emit (M n hn) y hy pos c tagged)
  · exact move (V := f) (dite_eq_right hn : M.epoch n c = _).symm (fun j : Empty => j.elim)

/-- Every active outer step expands the conditioned product on precisely its
actual attained inner program histograms and complete routed successor states. -/
theorem advance_sum (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i) (n : ℕ) (hn : n < T)
    (c : Fin (fan S) → Admissible good n)
    (tagged : ∀ i, Tracked (Port (fan S) Team n) Param Gadget exp (c i).val.pack.layout)
    (x : Ports (width bits (fan S) (n+1))) :
    (∏ i, ((tagged i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((advance M y hy pos n c tagged q).valued values).tensor x := by
  let f := fun a : Admissible good (n+1) => Tracked (Port (fan S) Team (n+1)) Param Gadget exp a.val.pack.layout
  let v := fun a (z : f a) => (z.valued values).tensor x
  refine (correct (M n hn) y hy pos values lookup c tagged x).trans ?_
  unfold advance
  rw [dite_eq_left hn]
  exact (sum_move (V := f) (dite_eq_left hn : M.epoch n c = _).symm (emit (M n hn) y hy pos c tagged) v).symm

variable [Fintype Hidden] (bottom : Admissible good 0)
    (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

/-- The tagged terminal for an actual accepted sequence of public histograms
and independent private inputs in the row-major physical bundle order. -/
noncomputable def terminal (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden) :
    Tracked (Port (fan S) Team T) Param Gadget exp ((packHistory bottom M.epoch T).term q).val.pack.layout :=
  Outer.term (fun _ (a : Admissible good _) => a.val.pack.layout) bottom M.epoch base (advance M y hy pos) T z q

/-- Sum of the actual returned conditioned tensors over the enriched geometry
histories and the hidden bundle assignments. The reference field and enriched
machine can be fixed before choosing the specialized field of this evaluation. -/
theorem terminal_sum (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports (fun q : Fin ((fan S)^T) × P => bits q.2)) :
    (∏ i, ∑ z : Hidden, ((base z).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ∑ z, ((terminal M y hy pos bottom base q z).flat.valued values).tensor x :=
  Outer.sum_private_and_public (fun _ (a : Admissible good _) => a.val.pack.layout) bottom M.epoch base
    (advance M y hy pos) values T (advance_sum M y hy pos values lookup) T le_rfl x

end Diagonal.CellEntries.EnrichedOuterReplay

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalEnrichedReplayPayload

/-! # Scalar occurrence budgets through actual enriched dense program histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedSiteReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing PackedHistoryCircuit.Normalized
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m d exp : ℕ} [NeZero D] {K E P Team Param Gadget : Type} [Field K] [Field E]
  [Fintype P] [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
  {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {A : ℕ → Type u}
  {view : S.GeometricView d P bits A} {F : S.EnrichedProgram d view}

omit [NeZero D] [Field K] in
private theorem save_payload {Q I : Type} [Fintype I] {n cap : ℕ} {widths : Q → ℕ}
    (p z : PlacedPack D Q widths K I n) (number : p.pack.layout.Edge ↪ Fin cap)
    (eq : z = p.dense number) (t : Tracked Team Param Gadget exp p.pack.layout)
    (r : RecordData p.pack.layout) (bound : PayloadBound t.tags r.payload) :
    let save : Storage p.pack.layout z.pack.layout := by rw [eq]; exact Storage.dense _ number
    PayloadBound (save.tracked t).tags
      (transferData eq.symm (⟨r.prior,r.payload⟩ : RecordData (p.dense number).pack.layout)).payload := by
  subst z
  exact bound.stored (Storage.dense _ number)

variable (save : F.SaveNames) (y : e.Entry → E)
  (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
    MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

omit [Fintype P] in
/-- Record fields and tagged entries are saved using the same physical dense
cable numbering and the same attained profile. -/
theorem move_payloadBound {j : ℕ} (hj : j < S.rounds) (c : Fin S.fanIn → A j)
    (tags : ∀ i, Tracked Team Param Gadget exp (view j (c i)).pack.layout)
    (r : ∀ i, RecordData (view j (c i)).pack.layout) (q : (F.stage ⟨j,hj⟩ c).Index e)
    (old : ∀ i, PayloadBound (tags i).tags (r i).payload) :
    PayloadBound (((storage save) ⟨j,hj⟩ c q).tracked
      (DenseReplay.stageOutput (F.stage ⟨j,hj⟩ c) tags e y hy pos q)).tags (F.saveData save ⟨j,hj⟩ c q r).payload := by
  let i : Fin S.rounds := ⟨j,hj⟩
  let s := F.stage i c
  let raw : RecordData (s.result e q).pack.layout :=
    ⟨s.resultPrior e q (fun h => (r h).prior),s.resultPayload e q (fun h => (r h).payload)⟩
  have stage := DenseReplay.stageOutput_payloadBound s tags e y hy pos q (fun h => (r h).payload) old
  exact save_payload (s.result e q) (view (j+1) (F.advance i c q)) (save.number i c q)
    (save.stored i c q) (DenseReplay.stageOutput s tags e y hy pos q) raw stage

/-- Enumerate the original team positions as in the nested tagged replay. -/
noncomputable local instance {n : ℕ} : Fintype (Port S.fanIn Team n) := Replay.batchFinite S.fanIn Team n

omit [Fintype P] in
/-- Through the complete nested tree, the conditioned specialized tags on every
actual stored history obey the very `F.replayRecords` payload at that history. -/
theorem replay_payloadBound (n : ℕ) (hn : n ≤ S.rounds) (flat : Fin (S.fanIn^n) → A 0)
    (tags : ∀ i, Tracked Team Param Gadget exp (view 0 (flat i)).pack.layout)
    (r : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (old : ∀ i, PayloadBound (tags i).tags (r i).payload) (q : F.FlatHist n hn flat) :
    PayloadBound (Replay.publicReplay F.system (fun j a => (view j a).pack.layout)
      (DenseReplay.move F y hy pos (storage save)) n hn _ (Replay.flatInputs _ n flat tags) q).tags
      (F.replayRecords save n hn flat r q).payload := by
  induction n with
  | zero => exact old 0
  | succ n ih =>
    let hj := Nat.lt_of_succ_le hn
    let sub (j : Fin S.fanIn) (x : Fin (S.fanIn^n)) := flat (copyIndex S.fanIn n (j,x))
    let c (j : Fin S.fanIn) := (F.system.layer n).state
      ((F.system.histories n hj.le (leavesEquiv S.fanIn _ n (sub j))).term (q.1 j))
    let tr (j : Fin S.fanIn) := Replay.publicReplay F.system (fun l a => (view l a).pack.layout)
      (DenseReplay.move F y hy pos (storage save)) n hj.le _
      (Replay.flatInputs _ n (sub j) (fun x => tags (copyIndex S.fanIn n (j,x)))) (q.1 j)
    let recs (j : Fin S.fanIn) := F.replayRecords save n hj.le (sub j) (fun x => r (copyIndex S.fanIn n (j,x))) (q.1 j)
    have bounds (j) : PayloadBound (tr j).tags (recs j).payload :=
      ih hj.le (sub j) (fun x => tags (copyIndex S.fanIn n (j,x))) (fun x => r (copyIndex S.fanIn n (j,x)))
        (fun x => old _) (q.1 j)
    exact move_payloadBound (F := F) save y hy pos hj c tr recs q.2 bounds

variable {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution F input route)

/-- Flattening the external port labels does not alter the scalar counts at an
internal site. The attained specialized site term is charged to its own stored
record map from the enriched program. -/
theorem term_payloadBound (t : ∀ i, Tracked Team Param Gadget exp (input i).layout)
    (r : ∀ i, RecordData (input i).layout) (old : ∀ i, PayloadBound (t i).tags (r i).payload)
    (q : F.Hist run.flat) :
    PayloadBound (term run save y hy pos t q).tags (run.recordFields r save q).payload := by
  have result := replay_payloadBound save y hy pos S.rounds le_rfl run.flat (fun i => installed run i (t i))
    (fun i => (run.initialSites i).installedData (run.inputFields r i)) (fun i => installed_payloadBound run r i (t i) (old i)) q
  exact fun v z x g => result v z _ g

end Diagonal.CellEntries.EnrichedSiteReplay

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEnrichedNodeFrame

/-! # Compiling a scheduled node on the actual named child arrays

The dense-receipt circuit reads the canonical product tile and catalog fields
from the children's stored pins. Reindexing its outputs to the scheduled
successor rectangle preserves the gate count, the selected receipt, and the
accepted history words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourceTemplate

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Hecke Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PublicDenseReceipt Shortening.PublicParallel
open Shortening.PreparedBins Shortening.StaticRows BankCircuit NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)

/-- A single choice of compiler constants covers every scheduled depth and
rectangle. The circuit reads the supplied named predecessor words and returns
the scheduled-node semantics for all accepted histograms, with precisely the
native front-end and dense serializer gate bound. -/
theorem scheduledNode_frames (hm : 0 < m) :
    ∃ P₀ cut : ℕ, ∃ front : FrontCosts, ∃ C p F s : ℕ, 0 < P₀ ∧
      ∀ {P : Type} {bits : P → ℕ} (old lev d k : ℕ) (hold : old=lev+2*src.word)
        (_ : src.floor ≤ lev) (_ : 1 ≤ d) (_ : lev+1=d+2*src.word) (hk : 0<k)
        (_ : cut ≤ old+1) (V E V' E' seeds W w : ℕ) (S' : Finset (HyperbolicHost (Cube D)))
        (_ : S'=src.bins.successorSites src.word e)
        (_ : V'=siteCapacity e (k*V) seeds) (_ : E'=edgeCapacity e (k*E) seeds)
        (_ : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds),
        let vol := Fintype.card (Cube D → Deck (lev+1))
        let q := Fintype.card (Cube D)
        let data := Fintype.card (ProductSlots q (old+1) ⊕ ↥S)
        P₀ < 2^w → k*W < 2^w → packRunWidth vol P₀ k W ≤ w →
        k*V ≤ 2^w → seeds ≤ 2^w → V' ≤ 2^w → E' ≤ 2^w →
        Nat.clog 2 (DirectoryCircuit.widthMultiplier e*(k*W)+1) ≤ w →
        ∃ f : Frame ((Fin k × Pins S (old+1) V E w) ⊕ Words (Seed src.bins lev) e.count w)
          (Pins S' (lev+1) V' E' w ⊕ Unit),
          (∀ T l, k*E ≤ T → w ≤ Nat.clog 2 (T+1) → d+1 ≤ l →
            Nat.clog 2 (seeds+k*E)+(Nat.clog 2 (Fintype.card src.bins.Bin)+keyWidth q (d+2*src.word))+w+1 ≤ l →
            w+Nat.clog 2 (e.count+1)+1 ≤ l →
            f.size ≤ front.bound k V E w data (Fintype.card src.bins.types) q (lev+1) src.word vol T +
              SelectedNodeCost.backend (Fintype.card src.bins.Bin) ((sitePattern (n := src.word) src.bins).bins)
                q src.word C p F s k V E seeds d l) ∧
          NodeRun.{u,v} (P := P) (bits := bits) src hold hk S' W f := by
  obtain ⟨P₀,cut,front,C,p,F,s,hP,make⟩ := selectedOperands_frames src hm
  refine ⟨P₀,cut,front,C,p,F,s,hP,?_⟩
  intro P bits old lev d k hold floor hd level hk hcut V E V' E' seeds W w S' hs hv he seed
  subst old
  intro vol q data hden fits run fitsV fitsSeed fitsV' fitsE' hword
  let Data := ProductSlots q (lev+2*src.word+1) ⊕ ↥S
  let field := segmentField (factorEnum D) S (lev := lev+2*src.word) rfl
  have hw : W < 2^w := (Nat.le_mul_of_pos_left W hk).trans_lt fits
  obtain ⟨O,native,keySize,oldCost,cost,reads⟩ := make (P := P) (bits := bits) lev d k floor hd level hk (by omega)
    (Data := Data) V E seeds W w field seed hden hw run fitsV fitsSeed (hv ▸ fitsV') (he ▸ fitsE') hword
  obtain ⟨f,hsize,hsem⟩ := node_from_native.{u,v} (P := P) (bits := bits) src hm hk level seed
    hs hv he fits native O keySize oldCost (by
      intro Extra child prep ready cap
      exact reads (fun i => (child i).placed) (fun i => (child i).names.sites) (fun i => (child i).names.cables)
        (fun i => (child i).names.dummy) (fun z => (child z.1).words z.2) prep
        (fun i => (ready i).present) (fun i => (ready i).geometry) cap)
  refine ⟨f,?_,hsem⟩
  intro T l hE hW hD hL hG
  rw [hsize]
  exact cost T l hE hW hD hL hG

end PackedHistoryCircuit.Normalized.SourceTemplate

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEnrichedNamedPath

/-!
# The assigned state and physical kernel family of a finite prepared path

Every level stores its actual occupied table, sparse directory and local
geometric invariant. The histogram pins of the normalized history are
identified with the concrete seed, term and bit triple of each physical node.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath

open Crossing Cover Cover.Frame Epoch Epoch.Round Shortening Shortening.Adaptive Packing Physical
open Shortening.PublicRelative Shortening.PreparedBins NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u v
variable {D m b k : ℕ} [NeZero D] {K : Type u} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} (p : SourcePath b e h H ν) (last high : ℕ) (V E : ℕ → ℕ) (w : ℕ)

/-- Actual occupied public rows at each path level, with one shared word width. -/
noncomputable abbrev StatePins (j : ℕ) := Pins (p.catalog j) (p.asPath.depth last high j+1) (V j) (E j) w

/-- A named physical pack carrying its whole assigned state and any retained local payload. -/
noncomputable abbrev NamedAt (P : Type) (bits : P → ℕ) (k : ℕ) (Extra : ℕ → Type v) (j : ℕ) :=
  NamedState.At (D := D) (K := K) (lev := p.asPath.depth last high) (V := V) (E := E)
    (W := p.StatePins last high V E w) (Extra := Extra) (k := k) (bits := bits) j

variable [Fintype P] {Extra : ℕ → Type v} (cap : ℕ → ℕ)

/-- Admissibility of the literal named input, with expanded records for the
next count bound. The parameter allows further invariants on the actual
payload and full assigned pin vector. -/
structure NamedGood
    (keep : ∀ j, p.NamedAt last high V E w P bits k Extra j → Prop)
    (j : ℕ) (x : p.NamedAt last high V E w P bits k Extra j) : Prop where
  /-- The selected physical node's sites, charged segments and true midpoints. -/
  placed : Catalog.PlacedAt (p.catalog j) h x.placed
  /-- The stored bits encode the named directory, including cable occupancy. -/
  reads : x.names.Reads (p.catalog j) (segmentField (factorEnum D) (p.catalog j) rfl) x.words
  /-- The current layer's per-tile bound pays for all cable widths. -/
  expanded : ∃ r, RecordsWithin x.placed r true (cap j)
  /-- Further facts retained about this particular assigned state. -/
  retained : keep j x

/-- A native frame using ordinary seed/term/bit triples before reindexing
to the normalized program's histogram pins. -/
noncomputable abbrev Node (k : ℕ) (i : Fin b) :=
  Frame ((Fin k × p.StatePins last high V E w i.val) ⊕
    Shortening.PublicDenseReceipt.Words (Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1))) e.count w)
    (p.StatePins last high V E w (i.val+1) ⊕ Unit)

/-- The single physical node family assembled using the canonical history pins. -/
noncomputable def namedKernels (nodes : ∀ i : Fin b, p.Node last high V E w k i) :
    Steps k b (p.StatePins last high V E w)
      (Pin (Cube D) (fun i => (p.pattern i).bins.Bin) (p.asPath.depth last high) e.count (fun _ => w)) :=
  fun j hj => scheduled (nodes ⟨j,hj⟩) (pinEquiv (I := Cube D) (B := fun i => (p.pattern i).bins.Bin) (depth := p.asPath.depth last high) (e := e) (fun _ => w) ⟨j,hj⟩) id

omit [Fintype P] in
/-- Reindexing a physical node to the public history preserves its entire gate count. -/
theorem namedKernels_size (nodes : ∀ i : Fin b, p.Node last high V E w k i) (i : Fin b) :
    (p.namedKernels last high V E w nodes i.val i.isLt).size = (nodes i).size := scheduled_size ..

end PackedHistoryCircuit.Normalized.SourcePath

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalRowOuter

/-! # Fixed numeric host lookup through all outer sorted site epochs

The row allocated to an original public port is computed from the initial
site row and the leaf digits in each epoch's padded schedule. The complete
site and cable directories use the measured dense factory's own branch index.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Cover Crossing Shortening Adaptive Packing Packing.PhysicalEpochs Epoch Epoch.Round CellEntries PublicCapacity
open PackedHistoryCircuit
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Actual seed rectangle size for a given outer level and inner round. -/
noncomputable def seedCount (start t n : ℕ) :=
  if hi : n < S.rounds then
    Fintype.card ((Cube D → Deck (S.level (start-S.drop*(t+1)-1) (n+1)+1)) ×
      (S.source.asPath.pattern ⟨n,hi⟩).Bin)
  else 0

/-- The seed names are fixed before the profile, in the full public rectangle. -/
noncomputable def seedNumber (start t : ℕ) (i : Fin S.rounds) :
    ((Cube D → Deck (S.level (start-S.drop*(t+1)-1) (i.val+1)+1)) ×
      (S.source.asPath.pattern i).Bin) ↪ Fin (seedCount S start t i.val) :=
  (Fintype.equivFin _).toEmbedding.trans (finCongr (by simp only [seedCount,dite_eq_left i.isLt])).toEmbedding

/-- The scheduled padded site and cable dimensions at an outer boundary. -/
noncomputable abbrev outerShape (start : ℕ) (initial : Shape) :=
  epochRows e S.fanIn S.rounds ⌈S.budget/S.radius⌉₊ (seedCount S start) initial

/-- Fixed child offset of a given outer epoch, computed from the inner child
digits and the same public row capacities used by the dense program. -/
noncomputable def outerOffset (start : ℕ) (initial : Shape) (t : ℕ) (u : Fin (S.fanIn^S.rounds)) :=
  let base := (outerShape S start initial t).subdivide ⌈S.budget/S.radius⌉₊
  flatOffset (fun j (i : Fin S.fanIn) => i.val*capacities e S.fanIn base.sites (seedCount S start t) j) S.rounds u

variable {S} (program : Factory.Dense.Programs S) {start T : ℕ}
    (deep : (Factory.ofDenseSchedule program).floor+1+(Factory.ofDenseSchedule program).drop*T ≤ start)
    (initial : Shape)

/-- The actual rows produced by one physical sorted epoch, together with its
numeric lookup for every supplied original port. -/
noncomputable def stageRows {t : ℕ} (ht : t < T)
    (c : Fin (Factory.ofDenseSchedule program).fan → (Factory.ofDenseSchedule program).State bits start t)
    (rows : ∀ j, Rows (outerShape S start initial t) (c j).pack.layout) :
    ∀ q : ((Factory.ofDenseSchedule program).epoch deep t c).Index,
      {s : Rows (outerShape S start initial (t+1))
          (((Factory.ofDenseSchedule program).epoch deep t c).term q).pack.layout //
        ∀ i p, (s.site ((((Factory.ofDenseSchedule program).epoch deep t c).term q).pack.layout.attach (i,p))).val =
          outerOffset S start initial t i + ((rows i).site ((c i).pack.layout.attach p)).val} := by
  unfold Factory.epoch
  rw [dite_eq_left ht]
  intro q
  let run := DenseTerminal.execution program deep ht c
  exact ⟨denseEpochDirectory run _ (seedCount S start t) (seedNumber S start t) rows q,
    denseEpochDirectory_attach run _ (seedCount S start t) (seedNumber S start t) rows q⟩

variable (bottom : (Factory.ofDenseSchedule program).State bits start 0)
    (rows : Rows initial bottom.pack.layout)

/-- Replay all selected sparse row embeddings along the actual outer history. -/
noncomputable def outerDirectory :
    (n : ℕ) → n ≤ T → (q : ((Factory.ofDenseSchedule program).histories deep bottom n).Index) →
    Rows (outerShape S start initial n) (((Factory.ofDenseSchedule program).histories deep bottom n).term q).pack.layout
  | 0, _, _ => rows
  | n+1, hn, q =>
    (stageRows program deep initial (Nat.lt_of_succ_le hn)
      (fun j => ((Factory.ofDenseSchedule program).histories deep bottom n).term (q.1 j))
      (fun j => outerDirectory n (Nat.le_of_succ_le hn) (q.1 j)) q.2).val

/-- Arithmetic evaluation of the original port row in the true attained
terminal directory. All quantities on the right precede the history index. -/
theorem outerDirectory_attach (n : ℕ) (hn : n ≤ T)
    (q : ((Factory.ofDenseSchedule program).histories deep bottom n).Index)
    (p : Port (Factory.ofDenseSchedule program).fan P n) :
    let F := Factory.ofDenseSchedule program
    let z := portEquiv F.fan P n p
    ((outerDirectory program deep initial bottom rows n hn q).site
      (((F.histories deep bottom n).term q).pack.layout.attach p)).val =
      flatOffset (outerOffset S start initial) n z.1 + (rows.site (bottom.pack.layout.attach z.2)).val := by
  induction n with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    rcases p with ⟨i,p⟩
    let F := Factory.ofDenseSchedule program
    let H := F.histories deep bottom n
    let hl := Nat.lt_of_succ_le hn
    let c := fun j : Fin F.fan => H.term (q.1 j)
    let old := fun j : Fin F.fan => outerDirectory program deep initial bottom rows n hl.le (q.1 j)
    have he := (stageRows program deep initial hl c old q.2).property i p
    have hi := ih hl.le (q.1 i) p
    dsimp only at hi ⊢
    refine he.trans ((congrArg (outerOffset S start initial n i + ·) hi).trans ?_)
    let z := portEquiv F.fan P n p
    let f := outerOffset S start initial
    let leaf := (rows.site (bottom.pack.layout.attach z.2)).val
    change f n i + (flatOffset f n z.1 + leaf) = flatOffset f (n+1) (copyIndex F.fan n (i,z.1)) + leaf
    exact (Nat.add_assoc ..).symm.trans (congrArg (· + leaf) (flatOffset_succ f n i z.1).symm)

/-- The numeric ID of the retained original attachment can be computed
without reading a history bit. The left side follows the true compressed
host map and the real sparse row table for that history. -/
theorem retained_name (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index)
    (u : Fin ((Factory.ofDenseSchedule program).fan^T)) (p : P) :
    let host := denseOuterHosts program deep bottom q
    ((outerDirectory program deep initial bottom rows T le_rfl q).site (host.site ⟨u,bottom.pack.layout.attach p⟩)).val =
      flatOffset (outerOffset S start initial) T u + (rows.site (bottom.pack.layout.attach p)).val := by
  let F := Factory.ofDenseSchedule program
  let lookup (z : Fin (F.fan^T) × P) :=
    flatOffset (outerOffset S start initial) T z.1 + (rows.site (bottom.pack.layout.attach z.2)).val
  let host := denseOuterHosts program deep bottom q
  let dir := outerDirectory program deep initial bottom rows T le_rfl q
  exact (congrArg (fun v => (dir.site v).val) (host.attach (u,p)).symm).trans
    ((outerDirectory_attach program deep initial bottom rows T le_rfl q ((portEquiv F.fan P T).symm (u,p))).trans
      (congrArg lookup ((portEquiv F.fan P T).apply_symm_apply (u,p))))

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkPorts

/-! # Static port columns throughout the work-width replay

An argument keeps its host row through a subdivision and dense save. When
child rectangles are concatenated its new public host row acquires only
the child's rectangle offset. Thus the incidence scan can use constant
argument pointer/width columns fixed before any histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicCapacity
open Shortening.Adaptive Cover Epoch Epoch.Round PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

/-- Public exterior pointer and width columns, independent of the selected histogram. -/
structure Ports (n : ℕ) where
  /-- Site row stored as the attachment pointer for each port slot. -/
  host : Fin n → ℕ
  /-- Width in bits of the port at each slot, including zero-width vacant slots. -/
  width : Fin n → ℕ

/-- Physical correctness of the static port columns, including unoccupied
slots. The host field of an empty port is irrelevant to the virtual scan. -/
structure Ports.Reads {n V D : ℕ} (p : Ports n) {P : Type} {bits : P → ℕ}
    (N : Network D P bits) (sites : N.Site ↪ Fin V) (id : P ↪ Fin n) : Prop where
  attach : ∀ a, p.host (id a) = (sites (N.attach a)).val
  size : ∀ a, p.width (id a) = bits a
  hole : ∀ i, i ∉ Set.range id → p.width i = 0

/-- The fixed port header of a parallel/sewn stage. The child pointer
offsets use the entire public site rectangle, including holes. -/
def Ports.parallel {n : ℕ} (p : Ports n) (k V : ℕ) : Ports (k*n) where
  host i := let z := finProdFinEquiv.symm i; z.1.val*V+p.host z.2
  width i := p.width (finProdFinEquiv.symm i).2

variable {D m k V E n np d lev : ℕ} [NeZero D] {K Bin P : Type} [Field K] [Fintype Bin] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K (Cube D) d}
variable (e : PaidIdentity K D m) (s : Stage m Bin lev child) (q : s.Index e)
variable (names : ∀ i, (child i).pack.layout.Site ↪ Fin V)
variable (seed : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n)
variable (pdir : Directory (s.result e q) (siteCapacity e (k*V) n) E)
variable (p : Ports np) (id : P ↪ Fin np)

/-- Static exterior words of the selected dense output, obtained entirely
from the input columns and the fixed row-major placement. -/
theorem Ports.sewn (hs : pdir.sites = siteRows e s.input (parallelName names) seed)
    (old : ∀ i, p.Reads (child i).pack.layout (names i) id)
    (holes : ∀ i, i ∉ Set.range id → p.width i = 0) :
    (p.parallel k V).Reads ((s.result e q).dense pdir.cables).pack.layout pdir.dense.sites (Parallel.portRows k id) := by
  have pair (i : Fin k) (a : P) : finProdFinEquiv.symm (Parallel.portRows k id (i,a)) = (i,id a) :=
    finProdFinEquiv.symm_apply_apply _
  constructor
  · rintro ⟨i,a⟩
    simp only [Ports.parallel,pair,(old i).attach,Directory.dense_sites,hs]
    change i.val*V+(names i ((child i).pack.layout.attach a)).val = (names i ((child i).pack.layout.attach a)).val+V*i.val
    ac_rfl
  · rintro ⟨i,a⟩
    simpa only [Ports.parallel,pair] using (old i).size a
  · intro z hz
    obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective z
    have hr : r ∉ Set.range id := by rintro ⟨a,rfl⟩; exact hz ⟨(i,a),rfl⟩
    simpa only [Ports.parallel,Equiv.symm_apply_apply] using holes r hr

variable {s₀ : Shape} (N : Network D P bits) (rows : Rows s₀ N) (route : N.WireRoutes)
    (extra : ℕ) (fits : ∀ e, route.interior e ≤ extra)

omit [NeZero D] in
/-- Subdivision leaves the argument pointers at the original retained sites. -/
theorem Ports.subdivide (old : p.Reads N rows.site id) :
    p.Reads (N.subdivide route) (rows.subdivide route extra fits).site id := by
  exact ⟨old.attach,old.size,old.hole⟩

omit [NeZero D] [Field K] in
/-- Flattening an inner epoch only changes the exterior argument type. Its
source header and all its numerical row values are reused. -/
theorem Ports.flatten {b : ℕ} (pack : Pack D (Port k P b) (Adaptive.width bits k b) K)
    (sites : pack.layout.Site ↪ Fin V) (port : Port k P b ↪ Fin np) (old : p.Reads pack.layout sites port) :
    p.Reads (flattenPack b pack).layout sites (Flat.portRows b port) := by
  constructor
  · intro a; exact old.attach ((portEquiv k P b).symm a)
  · intro a
    change p.width (port ((portEquiv k P b).symm a)) = bits a.2
    simpa only [Equiv.apply_symm_apply] using (old.size ((portEquiv k P b).symm a)).trans (width_portEquiv bits k b _)
  · intro i hi
    apply old.hole i
    rintro ⟨u,rfl⟩
    apply hi
    exact ⟨portEquiv k P b u,congrArg port ((portEquiv k P b).symm_apply_apply u)⟩

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedOuterSiteFieldRows

/-! # Physical cable and port directories for field models across an epoch

The old input programs pass through the actual initial subdivisions. The
inner row certificate uses these same occupied leaf cables and the returned
outer rectangle uses its terminal cables and flattened free ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Diagonal.ExternalSew Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P]
    {bits : P → ℕ} {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    {oldCap newCap : ℕ} (oldPort : Port (fan S) P t ↪ Fin oldCap)
    (nextPort : Port (fan S) P (t+1) ↪ Fin newCap)

namespace Epoch

/-- The true occupied rows of an installed input subdivision, transported along
the original pack and realization equalities of this same physical run. -/
noncomputable def installedFieldRows (c : Fin (fan S) → Admissible good t) (i : Fin (fan S)) :
    Rows ((shape t).subdivide ⌈S.budget/S.radius⌉₊) (E.view 0 ((E.run c).flat i)).pack.layout := by
  let run := E.run c
  let a := run.initialSites i
  let orig := RowTrace.sameRows (congrArg Pack.layout (run.originalPack i).symm) (c i).val.rows
  exact RowTrace.sameRows (congrArg (fun p => p.pack.layout) a.realizes.symm) (orig.siteRoutes a.routes S.radius)

/-- Input, inner and return row witnesses for the exact selected outer epoch. -/
structure FieldRows where
  /-- Actual per-stage sparse names in the native normalized program. -/
  layout : E.F.SiteModelRows E.saveNames rows
  /-- The incoming named leaf's cable rectangle has exactly the subdivision capacity. -/
  inputCap : (Fin (fan S) → Admissible good t) → layout.capacity 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).edges
  /-- Its occupied cable rows are the computed subdivision of the actual outer child. -/
  inputRows : ∀ c i z, (layout.edges 0 ((E.run c).flat i) z).val = ((E.installedFieldRows c i).edge z).val
  /-- The returned rectangle has the full terminal cable capacity. -/
  outputCap : (shape (t+1)).edges = layout.capacity S.rounds
  /-- Every true returned cable keeps the row actually stored at the attained terminal state. -/
  outputRows : ∀ c q z, ((E.rows c q).edge z).val = (layout.edges S.rounds ((E.run c).root q) z).val
  /-- The initial input ports are the external ports of the original child. -/
  inputPortCap : rows.nPort 0 = oldCap
  inputPorts : ∀ z, (rows.ports 0 z).val = (oldPort z).val
  /-- The returned port capacity is the terminal port capacity after flattening. -/
  outputPortCap : newCap = rows.nPort S.rounds
  outputPorts : ∀ z, (nextPort z).val = (Flat.portRows S.rounds (rows.ports S.rounds) z).val

end Epoch
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankEpochFactors

/-! # Fixed record multipliers for an actual installed site epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing InheritedBank
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- One uniform factor for a complete outer epoch of genuinely stored public site programs. -/
noncomputable def SiteSchedule.publicProgramFactor := 1040*S.bankRecordFactor

/-- A partial sequence of inner stages and its initial subdivision fit the full
epoch factor, before the terminal route is applied. -/
theorem SiteSchedule.partialProgramFactor_le (n : ℕ) (hn : n≤S.rounds) (B : ℕ) :
    (1+∑ i, loadMultiplier e*(S.source.pattern i).record*S.fanIn)^n*
      (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B) ≤
      S.publicProgramFactor*B := by
  let f := 1+∑ i, loadMultiplier e*(S.source.pattern i).record*S.fanIn
  let subdiv := 1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius))
  let b := 1040*subdiv*B
  have hf : 0 < f := Nat.add_pos_left (by decide : 0 < 1) _
  apply (Nat.mul_le_mul_right b (Nat.pow_le_pow_right hf hn)).trans
  apply (Nat.le_mul_of_pos_left (f^S.rounds*b) (show 0 < 1+S.finalCap by omega)).trans_eq
  change (1+S.finalCap)*(f^S.rounds*(1040*subdiv*B)) = 1040*((1+S.finalCap)*f^S.rounds*subdiv)*B
  ring

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end
