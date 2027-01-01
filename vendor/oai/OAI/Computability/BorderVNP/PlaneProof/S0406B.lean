module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0398
public import OAI.Computability.BorderVNP.PlaneProof.S0383
public import OAI.Computability.BorderVNP.PlaneProof.S0259
public import OAI.Computability.BorderVNP.PlaneProof.S0357
public import OAI.Computability.BorderVNP.PlaneProof.S0280
public import OAI.Computability.BorderVNP.PlaneProof.S0391
public import OAI.Computability.BorderVNP.PlaneProof.S0358
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part02

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalEnrichedAssignedBounds

/-! # Real parameter and scalar counts on the public program's own assigned paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 850000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance payloadBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type}
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

/-- On the original wired parse network every hidden fine assignment has zero
scalar occurrences. Subdivision, the selected sorted stages, their saved
public records and exterior sewing preserve the true expanded payload bound. -/
theorem tags_payload (fields : Epoch.Round.RecordData bottom.val.pack.layout)
    (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position) :
    PayloadBound (tags p fit W position free count M bottom installed y hy pos hg q z).tags
      (M.historyFields bottom fields T q).payload := by
  let seed := base (Gadget := Gadget) p fit W position bottom installed
  have leaf : ∀ z, PayloadBound (seed z).tags fields.payload := by
    intro leaf v zz x g
    have hz := Tracked.cast_no_gadgets (W.bundle (Gadget := Gadget) position copies leaf) installed.symm
      (W.bundle_no_gadgets (Gadget := Gadget) position leaf) v zz x
    change (counters (((W.bundle (Gadget := Gadget) position copies leaf).castLayout installed.symm).tags v zz x)).2 g ≤ _
    rw [hz]
    exact Nat.zero_le _
  exact enrichedSewn_payloadBound (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom
    installed y hy pos seed hg q z (M.historyFields bottom fields T q).payload
    (EnrichedOuterReplay.terminal_payloadBound M y hy pos bottom seed fields leaf q z)

/-- Exact numerical certificate for the scalar coordinates of a numbered
path in (11.2), on the evaluator's own physical profile and packed cube. -/
theorem assigned_counts_bound (fields : Epoch.Round.RecordData bottom.val.pack.layout)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (i : Pin)
    (u : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i)
    (g : Gadget) :
    (∑ t, (assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i u).counts t g) ≤
      (∑ v, (M.historyFields bottom fields T u.1).payload v) +
        Fintype.card (Packet cn cd (packet u.1).blocks × Vertex (cn+1)) :=
  Assigned.numbered_counts_le (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos ord
    (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) (fun q => (M.historyFields bottom fields T q).payload)
    (tags_payload p fit W position free count M bottom installed y hy pos hg fields) i u g

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedEnrichedTotalPayload

/-! # Total box payload on a true selected shortening history

Expanded records charge each original or newly installed box at its physical
tile. On the calibrated cover the number of occupied tiles is at most the
bottom slot count and the propagated local cap fits within the input length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs

open Crossing Epoch Epoch.Round Cover Shortening
open scoped Classical

/-- Sum of the payload stored in all physical boxes, counted by their reduced site. -/
theorem SiteCap.sum_payload_le {D d : ℕ} {K : Type*} {P I : Type} [Fintype P] [Fintype I]
    {bits : P → ℕ} {p : Pack D P bits K} {L : ℝ} {r : SiteRoutes p I d L}
    {fields : RecordData p.layout} {B : ℕ} (h : SiteCap r fields true B) :
    ∑ v, fields.payload v ≤ CoverScale.sites I d * B := by
  have loc (tile : I → Deck (d+1)) := h tile
  exact (payload_sum_le_tiles fields.prior fields.payload (fun v => reduceMove d (r.origin v)) B
    (fun tile => (Nat.le_add_left _ _).trans (loc tile))).trans_eq
    (congrArg (· * B) (card_eq_sites I d _))

end Packing.PhysicalEpochs

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing PhysicalEpochs
open PublicCapacity Diagonal TeamScales
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
variable {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
variable [∀ t, Fintype (W t)] {deep : S.floor+1+S.drop*T ≤ start}
variable {good : ∀ t, State S start P bits shape W t → Prop}
variable {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
variable (M : Machine.{_,u} deep good V w) (bottom : Admissible good 0)
    (fields : RecordData bottom.val.pack.layout)

set_option maxHeartbeats 900000 in
/-- Total physical host payload on each genuine selected history. -/
theorem historyFields_total_payload_le (B : ℕ) (hbase : SiteCap bottom.val.route fields true B)
    (t : ℕ) (q : (packHistory bottom M.epoch t).Index) :
    ∑ v, (M.historyFields bottom fields t q).payload v ≤
      CoverScale.sites (Cube D) (depth S start t) * (S.recordFactor^t * B) :=
  (M.historyFields_bound bottom fields true B hbase t q).sum_payload_le

/-- The selected schedule's cover and calibrated growth give a quadratic
bound for every terminal host payload together, on the same history. -/
theorem historyFields_total_payload_at_scale {a x : ℕ} (scales : EpochScales S a x)
    {n r B : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hsite : (CoverScale.sites (Cube D) start : ℝ) ≤ r*(n : ℝ)^(9/10 : ℝ))
    (small : 1+B ≤ width n (1/2:ℝ)) (hbase : SiteCap bottom.val.route fields true B)
    (t : ℕ) (ht : t ≤ epochs scales.τ n) (q : (packHistory bottom M.epoch t).Index) :
    ∑ v, (M.historyFields bottom fields t q).payload v ≤ (r*n+1)^2 := by
  have expo : (n:ℝ)^(9/10:ℝ) ≤ n := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1≤(n:ℝ))
      (by norm_num : (9/10:ℝ) ≤ 1)
  have hstart : CoverScale.sites (Cube D) start ≤ r*n := by
    exact_mod_cast hsite.trans (mul_le_mul_of_nonneg_left expo (Nat.cast_nonneg _))
  have tiles : CoverScale.sites (Cube D) (depth S start t) ≤ r*n :=
    (PublicCapacity.tiles_mono (Cube D) (Nat.succ_le_succ (Nat.sub_le start (S.drop*t)))).trans hstart
  have cap := (SelectedSchedule.caps_le_length S scales hn small).1 t ht
  rw [SelectedSchedule.boundary_add] at cap
  have per : S.recordFactor^t * B ≤ n := (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans cap
  have bound := (M.historyFields_total_payload_le bottom fields B hbase t q).trans (Nat.mul_le_mul tiles per)
  have rn : n ≤ r*n := by simpa only [one_mul] using Nat.mul_le_mul_right n hr
  exact bound.trans ((Nat.mul_le_mul (Nat.le_add_right ..) (rn.trans (Nat.le_add_right ..))).trans_eq (sq _).symm)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSelectedEpochNodeFrames

/-! # Realizing all physical combining frames in an executed epoch

At the actual starting depth, the public range theorem supplies every positive
decoder depth, selector width and allocated rectangle. Thus one compiled
family operates on the epoch's assigned named states with the common
processor word width. Its gate, flag and histogram cost is measured on the
actual joined rectangle at each stage.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Cover.Frame Epoch Shortening Shortening.Adaptive Shortening.PublicDenseReceipt
open Packing PublicCapacity Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The template's seed count is exactly the size of the scheduled directory,
including the relative bin tag. -/
theorem stageSeeds_offset {start T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T)
    (i : Fin S.rounds) :
    S.source.stageSeeds S.last (S.high (EnrichedOuter.offset S start t)) i = seedCount S start t i := by
  have hl := level_offset S deep ht (i.val+1)
  simp only [SourcePath.stageSeeds,Seed,Fintype.card_prod,seedCount,dite_eq_left i.isLt]
  change Fintype.card (Cube D → Deck (S.level (EnrichedOuter.offset S start t) (i.val+1)+1)) * _ = _
  rw [hl]

/-- The checked range at the processor's actual public word width discharges
every numerical premise of the scheduled named-node compiler. -/
theorem Ranges.nodeRange {r n start T t : ℕ} {i : Fin S.rounds} {den cut : ℕ}
    (ranges : Ranges S r n start t i den cut) (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) :
    S.source.NodeRange S.last (S.high (EnrichedOuter.offset S start t)) S.fanIn
      (fun j => (before S start t j).sites) (fun j => (before S start t j).edges)
      (fun _ => (2*n*r)^2) (60*logWidth r n) i den cut := by
  let d := EnrichedOuter.offset S start t
  have level (j : ℕ) : S.source.asPath.depth S.last (S.high d) j = stageLevel S start t j :=
    level_offset S deep ht j
  have seed := stageSeeds_offset S deep ht i
  obtain ⟨a,ha,hlev,hfloor,hcut⟩ := ranges.depth
  obtain ⟨hd,hw,hscore,hs,_he,hsd,hv',he',hc,_pad,_log⟩ := ranges.words
  refine ⟨⟨a,ha,(congrArg (·+1) (level _)).trans hlev⟩, (level _) ▸ hfloor, (level _) ▸ hcut, ?_, ?_, ?_, ?_⟩
  · rw [seed,before_next]
    rfl
  · rw [seed,before_next]
    rfl
  · refine ⟨hd,hw,?_⟩
    rw [level]
    exact hscore
  · rw [seed]
    exact ⟨hs,hsd,hv',he',hc⟩

/-- For every sufficiently large length, all executed epochs admit their
actual named frame families, uniformly in the processor count and port type.
The full measured source receipt and the joined-rectangle work bound hold
for the same frames. -/
theorem eventually_epoch_nodes (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x) :
    ∃ C p : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := CoverScale.initialDepth (Cube D) r n
      ∀ t < epochs scales.τ n, ∀ {P : Type} {bits : P → ℕ},
        let high := S.high (EnrichedOuter.offset S start t)
        let V := fun j => (before S start t j).sites
        let E := fun j => (before S start t j).edges
        let w := 60*logWidth r n
        ∃ nodes : ∀ i : Fin S.rounds, S.source.Node S.last high V E w S.fanIn i,
          (∀ i, SourceTemplate.NodeRun.{u,v} (P := Port S.fanIn P i.val) (bits := width bits S.fanIn i.val)
            (S.source.pattern i) (S.source.stepDepth S.last high i) S.positiveFanIn
            (S.source.catalog (i.val+1)) ((2*n*r)^2) (nodes i)) ∧
          ∀ i, (nodes i).size+(2*S.fanIn+4)+Fintype.card (Words
            (Seed (S.source.pattern i).bins (S.source.asPath.depth S.last high (i.val+1))) e.count w) ≤
            rowWork C (CoverScale.sites (Cube D) start) (logWidth r n) p
              ((before S start t i).parallel S.fanIn) := by
  obtain ⟨den,cut,A,p,_hden,make⟩ := SourcePath.pathNode_frames.{u,v} S.source hm
  refine ⟨receiptFactor S.fanIn (bins S) A p,p,?_⟩
  filter_upwards [eventually_ranges S scales den cut,eventually_offsets S scales] with n range offsets
  intro r hr start t ht P bits high V E w
  have deep := (offsets r hr).1
  have hi (i : Fin S.rounds) : Ranges S r n start t i (den i) (cut i) := (range r hr).2 t ht i
  have hnode (i : Fin S.rounds) := Ranges.nodeRange S (hi i) deep ht
  obtain ⟨nodes,semantics,work⟩ := make (P := P) (bits := bits) S.last high S.fanIn S.positiveFanIn
    V E (fun _ => (2*n*r)^2) w hnode
  refine ⟨nodes,semantics,?_⟩
  intro i
  obtain ⟨_hd,_hw,_hscore,hs,he,_hseed,_hv',_he',_hc,hpad,_hlog⟩ := (hi i).words
  have hcost := work i (2^w) hs he hpad
  apply receipt_rowWork S (hi i) A p _
  have hlevel : S.source.asPath.depth S.last high (i.val+1) = stageLevel S start t (i.val+1) :=
    level_offset S deep ht _
  have hseed : S.source.stageSeeds S.last high i = seedCount S start t i := stageSeeds_offset S deep ht i
  simpa only [SourcePath.nodeRows,hlevel,hseed,CoverScale.sites,V,E,w] using hcost

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSelectedSeedRanges

/-! # The true repeated seed payload supplies the calibrated selector word

The seed uses the actual finite-cover channel width, grouped verifier input
and padded private descriptor. Its expanded-record allowance propagates
through each physical named combining stage at the processor word scale.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening Packing Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

omit [NeZero D] in
/-- The coordinate enumeration used by the seed's wired grid chooses exactly the
same rounded starting level as the physical cube-valued program. -/
theorem initialDepth_fin (n r : ℕ) :
    CoverScale.initialDepth (Fin (Fintype.card (Cube D))) r n = CoverScale.initialDepth (Cube D) r n := by
  simp only [CoverScale.initialDepth,CoverScale.sites,CoverScale.factor,Fintype.card_fun,Fintype.card_fin]

/-- A one-unit shift in the expanded seed budget fits within the larger
square-root allowance of the selector recurrence. -/
theorem eventually_shifted_fifth :
    ∀ᶠ n : ℕ in atTop, ∀ base : ℕ, base ≤ width n (1/5:ℝ) → 1+base ≤ width n (1/2:ℝ) := by
  filter_upwards [eventually_ge_atTop 1,eventually_rpow_gap (by norm_num : (1/5:ℝ)<1/2) 2] with n hn gap
  intro base hbase
  apply Nat.le_floor
  have one := Real.one_le_rpow (by exact_mod_cast hn : 1≤(n:ℝ)) (by norm_num : (0:ℝ)≤1/5)
  have small : (base:ℝ) ≤ (n:ℝ)^(1/5:ℝ) :=
    (by exact_mod_cast hbase : (base:ℝ) ≤ (width n (1/5:ℝ):ℝ)).trans (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
  push_cast
  linarith

/-- All calibrated count words fit starting from the concrete one-copy
channel and immutable padded descriptor. The fixed coefficient covers the
finite-direction catalog and the source's native record counts. -/
theorem eventually_seed_record_words {a x : ℕ} (s : EpochScales S a x) (headerFactor A : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let q := Fintype.card (Cube D)
      let degree := Fintype.card (DeckGrid.Direction q)
      let start := CoverScale.initialDepth (Cube D) r n
      let depth := start-1
      let H := DeckGrid.seedChannelWidth n r q depth
      let dB := DeckGrid.seedDescriptionWidth n r q depth (headerFactor*logWidth r n)
        (BottomGridBank.bodyBudget (DeckGrid.seedBoxCapacity n r q depth degree))
      ∀ base : ℕ, base ≤ A*width n (s.α:ℝ)*(1+H+dB) →
        1+base ≤ width n (1/2:ℝ) ∧
        ∀ t < epochs s.τ n, ∀ j ≤ S.rounds, Fintype.card (Cube D → Deck (S.level (EnrichedOuter.offset S start t) j+1)) *
          innerCap S base t j ≤ (2*n*r)^2 := by
  let q := Fintype.card (Cube D)
  let _ : NeZero q := ⟨Fintype.card_pos.ne'⟩
  have α : 0<(s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ : 0<(s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have copies := s.rate (epochCopies_pos S) (epochGrowth_bounds S x).2.1
  have one : (s.τ:ℝ)*Real.logb 2 (1:ℕ) ≤ (s.α:ℝ)/10 := by simp; positivity
  obtain ⟨ω,hω,seed⟩ := DeckGrid.eventually_seed_sewn_caps α s.alpha_small τ s.tau_small
    (epochCopies_pos S) (C := 1) (by decide) (copies.trans (by linarith)) one q
    (Fintype.card (DeckGrid.Direction q)) headerFactor A
  refine ⟨ω,hω,?_⟩
  filter_upwards [seed,eventually_shifted_fifth,eventually_record_words S s] with n caps room words
  intro r hr hrmax q' degree start depth H dB base hbase
  have hstart : 1 ≤ start := Nat.succ_pos _
  have level : depth+1 = CoverScale.initialDepth (Fin q) r n := by
    rw [initialDepth_fin (D := D)]
    change start-1+1=start
    omega
  have baseFit := (caps r hr hrmax depth level 0 base (Nat.zero_le _) hbase).2.2
  exact ⟨room base baseFit,words r hr base (room base baseFit)⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryNormalizedGrid

/-! # The assigned grouped grid at the base of the normalized site history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Packing.PhysicalEpochs Packing.DeckGrid
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction Shortening.PreparedBins
open Shortening.PublicCapacity Shortening.Adaptive
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge) (d : ℕ)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (copies : ℕ) {w : ℕ}

local notation "axes" => Fintype.card (Cube D)
local notation "N" => seedBundle G axes d order position copies
local notation "B" => SelectedSchedule.boundary S (d+1)
local notation "tileWidth" => GridHosts.inputBlockWidth r n axes d
local notation "O" => Pins S (d+1) B w

/-- The assigned bottom pack carries the exact public grid routes, tile and direction
numbers, arbitrary private field tables, and the words computed by the initializer. -/
noncomputable def seedState (table : (N).Tables K) (words : O 0 → Bool) :
    State S (d+1) (Fin (GridHosts.tileCount axes d)) (fun _ => copies*tileWidth) B O 0 :=
  ⟨⟨N,table⟩,seedRoutes S G d order position copies table,
    returnedRows (p := Pack.mk N table) (gridShape_zero S d) (groupedGridRows G axes d order position copies),
    fun _ => (1 : Fin axes → Deck (d+2)),words⟩

private theorem rowNumbers {D : ℕ} {P : Type} {K : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    {s s' : Shape} (hs : s' = s) (rows : Rows s p.layout) :
    (∀ v, ((returnedRows (p := p) hs rows).site v).val = (rows.site v).val) ∧
    (∀ a, ((returnedRows (p := p) hs rows).edge a).val = (rows.edge a).val) := by
  subst s'; exact ⟨fun _ => rfl,fun _ => rfl⟩

/-- The row of an exterior block is its original tile ordinal. The cable row is the
row-major pair of its source tile ordinal and its physical Cayley direction. -/
theorem seedState_rows (table : (N).Tables K) (words : O 0 → Bool) :
    let a := seedState S G d order position copies table words
    (∀ i, (a.rows.site (a.pack.layout.attach i)).val = i.val) ∧
    (∀ z : (N).Edge, (a.rows.edge z).val =
      (finProdFinEquiv (order.symm z.1,Fintype.equivFin (Direction axes) z.2)).val) := by
  intro a
  have ids := rowNumbers (Pack.mk N table) (gridShape_zero S d) (groupedGridRows G axes d order position copies)
  refine ⟨fun i => (ids.1 (order i)).trans ?_,ids.2⟩
  exact congrArg Fin.val (order.symm_apply_apply i)

set_option maxHeartbeats 1200000 in
/-- A single two-gate initializer supplies every physical row on all private tables of
the grouped seed. Its expanded budget is the measured box, cable, and external cost on
each original tile, with the supplied retained descriptor and payload fields. -/
theorem exists_seed_frame (σ : Type) [Fintype σ] (fit : GridHosts.tileCount axes d ≤ 2^w)
    (small : copies * seedChannelWidth n r axes d < 2^w) :
    ∃ base : Frame σ (O 0), base.size ≤ 2 ∧
    ∀ (table : (N).Tables K) (x : σ → Bool) (budget : ℕ → ℕ) (prior payload : (N).Site → ℕ),
      (∀ v, boxCost true (prior v) (payload v) +
        2*Fintype.card (Direction axes)*recordCost true (copies*seedChannelWidth n r axes d) +
        recordCost true (copies*tileWidth) ≤ budget 0) →
      Good budget 0 (seedState S G d order position copies table (base.eval x)) := by
  let zero : (N).Tables K := fun _ _ _ => 0
  let p := Pack.mk N zero
  let row := returnedRows (p := p) (gridShape_zero S d) (groupedGridRows G axes d order position copies)
  let route := seedRoutes S G d order position copies zero
  have fit' : (B 0).sites ≤ 2^w := by rw [gridShape_zero]; exact fit
  obtain ⟨base,cost,ready⟩ := RouteRows.ready_constant_frames (factorEnum D) p route row (fun _ => (1 : Fin axes → Deck (d+2))) σ fit' (fun _ => small)
  refine ⟨base,cost,?_⟩
  intro table x budget prior payload within
  constructor
  · obtain ⟨names,origins,present,active,hole,move⟩ := ready x
    exact ⟨names,origins,present,active,hole,move⟩
  · refine ⟨⟨prior,payload⟩,?_⟩
    intro tile
    let orderCube := GridShape.coordinate (d := d+1) (factorEnum D).symm
    let v := orderCube.symm tile
    have same : (fun y : (N).Site => reduceMove (d+1) ((seedRoutes S G d order position copies table).origin y) = tile)
        = (· = v) := by
      funext y
      rw [seed_origin]
      exact propext orderCube.eq_symm_apply.symm
    change @localRecords D _ (portFintype (k := fan S) (P := Fin (GridHosts.tileCount axes d)) (b := 0)) _
      N true prior payload (fun y => reduceMove (d+1) ((seedRoutes S G d order position copies table).origin y) = tile) ≤ budget 0
    rw [same,show portFintype (k := fan S) (P := Fin (GridHosts.tileCount axes d)) (b := 0) =
        Fin.fintype (GridHosts.tileCount axes d) from Subsingleton.elim _ _]
    exact (seed_localRecords G axes d order position copies true prior payload v).trans_le (within v)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end
