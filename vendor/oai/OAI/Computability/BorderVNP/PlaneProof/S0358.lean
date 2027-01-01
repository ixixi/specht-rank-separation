module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0350
public import OAI.Computability.BorderVNP.PlaneProof.S0309
public import OAI.Computability.BorderVNP.PlaneProof.S0340
public import OAI.Computability.BorderVNP.PlaneProof.S0281
public import OAI.Computability.BorderVNP.PlaneProof.S0256
public import OAI.Computability.BorderVNP.PlaneProof.S0302
public import OAI.Computability.BorderVNP.PlaneProof.S0349
public import OAI.Computability.BorderVNP.PlaneProof.S0331
public import OAI.Computability.BorderVNP.PlaneProof.S0341
public import OAI.Computability.BorderVNP.PlaneProof.S0111
public import OAI.Computability.BorderVNP.PlaneProof.S0332
public import OAI.Computability.BorderVNP.PlaneProof.S0178
public import OAI.Computability.BorderVNP.PlaneProof.S0170

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryNormalizedTransport

/-! # Exact boundary rows at equal congruence depths and rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive PublicCapacity

variable {q w a b : ℕ} {inner outer : Shape}

/-- Read the same route column after rewriting its depth and rectangle. -/
def returnedPin {Move : Type*} (hlev : a = b) (hshape : outer = inner) :
    RouteRows.Pins Move q (b+1) outer.sites outer.edges w →
    RouteRows.Pins Move q (a+1) inner.sites inner.edges w := by
  subst b; subst outer; exact id

variable {D : ℕ} {P I : Type} [Fintype I] {K : Type*} {bits : P → ℕ} {p : Pack D P bits K} {L : ℝ}

/-- Keep every real row number when the scheduled rectangle is rewritten. -/
def returnedRows (hshape : outer = inner) (rows : Rows inner p.layout) : Rows outer p.layout := hshape ▸ rows

/-- Keep the physical dummy endpoint attached to each vacant scheduled row. -/
def returnedDummy (hshape : outer = inner) (dummy : Fin inner.edges → p.layout.Site) :
    Fin outer.edges → p.layout.Site := hshape ▸ dummy

/-- The transported wires encode exactly the transported integral routes and
row directory, including dummy endpoints and the winning motion. -/
theorem returnedReady (enum : Fin q ≃ I) {route : SiteRoutes p I a L}
    {rows : Rows inner p.layout} {dummy : Fin inner.edges → p.layout.Site}
    {z : RouteRows.Pins (allowedMoves I L) q (a+1) inner.sites inner.edges w → Bool}
    (hlev : a = b) (hshape : outer = inner) (ready : RouteRows.Ready enum p route rows dummy z) :
    RouteRows.Ready enum p (reindexRoutes hlev route) (returnedRows hshape rows)
      (returnedDummy hshape dummy) (z ∘ returnedPin hlev hshape) := by
  subst b; subst outer; exact ready

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSeedSewnCaps

/-!
# Sewn record budgets at the actual seed description and channel widths

The private one-copy payload includes the whole opaque padded description.
The sparse initial count uses only public names. One admissible processor
exponent controls both charges and all outer histories.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew
open scoped Classical

/-- Specializing the two sewn resource estimates to the true finite-cover
width and complete one-copy private descriptor, with integral copy, epoch and
cell thresholds. The fixed bound A may include the direction catalog and
the native per-record constants. -/
theorem eventually_seed_sewn_caps {α τ : ℝ} (hα : 0 < α) (hα' : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) {fan C : ℕ} (hfan : 1 ≤ fan) (hc : 1 ≤ C)
    (fanGrowth : τ*Real.logb 2 fan ≤ α) (growth : τ*Real.logb 2 C ≤ α/10)
    (q degree headerFactor A : ℕ) [NeZero q] :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ depth, depth+1 = initialDepth (Fin q) r n →
      let H := seedChannelWidth n r q depth
      let cap := seedBoxCapacity n r q depth degree
      let dB := seedDescriptionWidth n r q depth (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n α
      let T := epochs τ n
      ∀ BP BE : ℕ, BP ≤ A*b → BE ≤ A*b*(1+H+dB) →
        5*b*(C^T*BP) ≤ width n (1/100) ∧ 7*(C^T*BE) ≤ width n (1/5) ∧ BE ≤ width n (1/5) := by
  obtain ⟨u,hu,hw⟩ := eventually_seed_capacity q hτ
  obtain ⟨v,B,hv,hB,htape⟩ := eventually_padded_seed_description hα hα' hτ ht q degree headerFactor
  have hcr : 1 ≤ (C:ℝ) := by exact_mod_cast hc
  obtain ⟨z,hz,hbud⟩ := eventually_sewn_resources hα' hτ ht hfan fanGrowth hcr growth 4
  let A₁ := (96*(4*(q:ℝ)+1)+1)*factor (Fin q)
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  let A₂ := (A:ℝ)*(1+A₁+B)
  have hA₂ : 0 ≤ A₂ := by dsimp [A₂]; positivity
  refine ⟨min u (min v z),lt_min hu (lt_min hv hz),?_⟩
  filter_upwards [hw,htape,hbud A₂ hA₂,eventually_ge_atTop 1] with n hW hT hS hn
  intro r hr room depth level H cap dB b T BP BE hp he
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have mono (γ : ℝ) (hγ : min u (min v z) ≤ γ) : (r:ℝ) ≤ 2^((n:ℝ)^γ) :=
    room.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le hn' hγ))
  have hH := (hW r hr (mono u (min_le_left ..)) depth level).1
  have hdB := (hT r hr (mono v ((min_le_right ..).trans (min_le_left ..))) depth level).2.1
  let L := (logWidth r n:ℝ)
  let N := (n:ℝ)^(1/10+τ/20)
  have hL : 1 ≤ L := by
    have h := Nat.clog_mono_right 2 (show 2 ≤ 2*n*r by nlinarith)
    change 1 ≤ (logWidth r n:ℝ)
    rw [Shortening.PublicCapacity.public_logWidth n r]
    exact_mod_cast ((by decide : 1 ≤ Nat.clog 2 2).trans h)
  have hN : 1 ≤ N := Real.one_le_rpow hn' (by linarith)
  have hH' : (H:ℝ) ≤ A₁*N*L^4 := hH.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 3 ≤ 4)) (by positivity))
  have hdB' : (dB:ℝ) ≤ B*N*L^4 := hdB
  have hsum : (1+H+dB:ℝ) ≤ (1+A₁+B)*(N*L^4) := by
    have h₁ : 1 ≤ N*L^4 := one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hL)
    nlinarith only [hH',hdB',h₁]
  have hA : (A:ℝ) ≤ A₂ := le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
  have pub : ((C^T*BP:ℕ):ℝ) ≤ A₂*(C:ℝ)^T*b := by
    push_cast
    have hp' : (BP:ℝ) ≤ A*b := by exact_mod_cast hp
    calc
      _ ≤ (C:ℝ)^T*(A₂*b) := mul_le_mul_of_nonneg_left (hp'.trans (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))) (by positivity)
      _ = _ := by ring
  have mass : ((C^T*BE:ℕ):ℝ) ≤ A₂*(C:ℝ)^T*b*N*L^4 := by
    have he' : (BE:ℝ) ≤ A*b*(1+H+dB) := by exact_mod_cast he
    push_cast
    calc
      _ ≤ (C:ℝ)^T*((A:ℝ)*b*((1+A₁+B)*(N*L^4))) := by gcongr; exact he'.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = _ := by dsimp [A₂]; ring
  have h := hS r hr (mono z ((min_le_right ..).trans (min_le_right ..))) (C^T*BP) (C^T*BE) pub mass
  refine ⟨h.1,h.2,?_⟩
  have hpow : 0 < C^T := pow_pos (by omega) _
  exact ((Nat.le_mul_of_pos_left BE hpow).trans (Nat.le_mul_of_pos_left _ (by decide : 0<7))).trans h.2

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridSeedTape

/-! # Exact fixed-length literal tapes for the actual prewired seed-grid boxes -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 2000000

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited InheritedBank Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped BigOperators Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance seedTapeDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "V₀" => GridHosts.tileCount q depth
local notation "width₀" => fun _ : Fin V₀ => GridHosts.inputBlockWidth r n q depth
local notation "lane₀" => GridHosts.wiredLane G V₀ Fintype.card_pos
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "S₀" => seedSiteCapacity n r q depth
local notation "H₀" => seedChannelWidth n r q depth
local notation "K₀" => seedBoxCapacity n r q depth (Fintype.card (Direction q))
local notation "body₀" => bodyBudget K₀

/-- Each true grouped external lane belongs to the same cell as the physically
routed original attached leaf. -/
theorem seedLane_aligned (p : Fin r × Fin (publicWidth G)) :
    order (lane₀ p).1 = cell position W.route ((W.routedFine position).attach p) := by
  exact ((wiredFine G d D W.trees).slotPlace_attach finProdFinEquiv (wiredLayout G d W.trees).distinct_input_leaves order (r*n) _ p).symm

/-- The true public one-copy grid seen by the sparse-bank initializer, with one
common-width external word at each tile. -/
noncomputable abbrev seedGrouped :=
  grouped (H := H₀) (src := fun e : (Fin q → Deck (depth+2)) × Direction q => e.1)
    (dst := fun e => e.1 * step q (depth+2) e.2) (W.routedFine position) (cell position W.route) position width₀ order

/-- A public group contributes exactly one input word, and the wire bits come
from at most two cable endpoints per Cayley direction. -/
theorem seedIncoming_le (c : Fin q → Deck (depth+2)) :
    incoming (W.seedGrouped position) c ≤ 2*Fintype.card (Direction q)*H₀ + GridHosts.inputBlockWidth r n q depth := by
  rw [incoming_eq_widths]
  have hi : incidentWidth (W.seedGrouped position) c ≤ 2*Fintype.card (Direction q)*H₀ := by
    change (∑ _ : {e : (Fin q → Deck (depth+2)) × Direction q // e.1 = c ∨ e.1*step q (depth+2) e.2 = c}, H₀) ≤ _
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (GridPadding.cayley_ends (step q (depth+2)) c)
  have hp : portWidth (W.seedGrouped position) c = GridHosts.inputBlockWidth r n q depth := by
    change (∑ _ : {i : Fin V₀ // order i = c}, GridHosts.inputBlockWidth r n q depth) = _
    have ht : Fintype.card {i : Fin V₀ // order i = c} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨order.symm c,order.apply_symm_apply _⟩,fun j => Subtype.ext (order.injective (j.property.trans (order.apply_symm_apply c).symm))⟩
    simp [ht]
  rw [hp]
  exact Nat.add_le_add_right hi _

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

/-- The complete private factor tape, including the staged source rows, actual
public-boundary ties, every zero constraint, and report suffix padding. -/
noncomputable abbrev seedStored : List Factor :=
  BottomGridBank.stored (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀ (W.seedLane_aligned position)
    siteID edgeID portID channelID groupID c (fun v => W.routedRules position (sidecarReport code) v.val) (3*S₀) S₀

/-- The initial physical site record repeats the same complete stored box in
each copy and ties its live external words to the one grouped tile input. -/
noncomputable abbrev seedBorn (copies : ℕ) : Inherited.Site :=
  BottomGridBank.born (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c
    (fun v => W.routedRules position (sidecarReport code) v.val) copies (3*S₀) S₀

/-- The actual compact report suffix, immediately after the true fine and public
incoming banks of one copy. -/
noncomputable abbrev seedPositions :=
  W.sidecarPositions position code siteID edgeID portID c (3*S₀+incoming (W.seedGrouped position) c)

private theorem seedDegree (v : (W.routedFine position).Site) : Fintype.card (CellBox.Lane (W.routedFine position) v) ≤ 3 :=
  let tri := (wiredFine G d D W.trees).trivalent_subdivide
    (BooleanLayout.trivalent (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d)) (wireRoutes position W.route)
  ((W.routedFine position).lane_count_le tri.1 v).trans (tri.2 v)

/-- Cardinality of the true immutable report positions fits the published common cap. -/
theorem seedPositions_length :
    (W.seedPositions position code siteID edgeID portID c).length ≤ S₀ := by
  rw [seedPositions,sidecarPositions,positions_length]
  apply (count_le_length _).trans
  simpa only [factors,List.length_map,siteList_length] using W.seed_sites_le position c

/-- Number of true fine-site records and full staged one-copy bank fit the published uniform capacity. -/
theorem seedBorn_room :
    Fintype.card {v : (W.routedFine position).Site // cell position W.route v = c} +
      bottomStride (3*S₀+incoming (W.seedGrouped position) c) S₀ ≤ K₀ := by
  have hs : Fintype.card {v : (W.routedFine position).Site // cell position W.route v = c} ≤ S₀ := W.seed_sites_le position c
  have hi := W.seedIncoming_le position c
  unfold bottomStride seedBoxCapacity
  omega

/-- Byte-for-byte encoded body of the actual box fits the reserved body region,
uniformly in the routes, field data and chosen physical row names. -/
theorem seedBody_room :
    (Packet.Source.boxBody (W.seedStored position code siteID edgeID portID channelID groupID c)).length ≤ body₀ := by
  apply stored_body_bits (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c
    (fun v => W.routedRules position (sidecarReport code) v.val) (3*S₀) S₀ (W.seed_stride_le position c)
    _ (W.seedDegree position) K₀ (W.seedBorn_room position c)
  simpa only [seedPositions,sidecarPositions,positions_length] using W.seedPositions_length position code siteID edgeID portID c

/-- A private literal of exactly the common published length, containing the
entire staged original box and its actual fixed-width report-position fields. -/
noncomputable def seedTape (header : ℕ) : Fin (seedDescriptionWidth n r q depth header body₀) → Bool :=
  Packet.Source.siteWithTally header body₀ (W.seedStored position code siteID edgeID portID channelID groupID c)
    (TallySidecar.bits header (W.seedPositions position code siteID edgeID portID c))

/-- Once the fixed literal is delivered, the opaque reader sees the full private
factor body and the tally reader sees the exact position words in its separate suffix. -/
theorem seedTape_delivered {w : ℕ} (mem : BurstRAM.Memory w) (header slot : ℕ)
    (received : ∀ j : Fin (seedDescriptionWidth n r q depth header body₀), (mem (slot+j.val)).val =
      (W.seedTape position code siteID edgeID portID channelID groupID c header j).toNat) :
    Packet.Source.Delivered (description := seedDescriptionWidth n r q depth header body₀)
        (fun a => (mem a).val) slot header (W.seedStored position code siteID edgeID portID channelID groupID c) ∧
      DiagonalTallyBits.WordsAt mem (slot+header+body₀) (TallySidecar.words header (W.seedPositions position code siteID edgeID portID c)) := by
  have hb := W.seedBody_room position code siteID edgeID portID channelID groupID c
  have hs := sidecar_room header body₀ _ (W.seedPositions_length position code siteID edgeID portID c)
  exact ⟨(Packet.Source.siteWithTally_read (fun a => (mem a).val) slot header body₀ _ _ hb hs received).1,
    TallySidecar.delivered_words mem slot header body₀ _ _ hb hs received⟩

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryNormalizedGridRoutes

/-! # Physical routes of the grouped initial deck grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch Shortening Packing Packing.PhysicalEpochs Packing.DeckGrid
open Diagonal.ExternalSew TeamContraction Shortening.PreparedBins Shortening.PublicCapacity
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (d : ℕ)

variable (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (copies : ℕ)
local notation "axes" => Fintype.card (Cube D)
local notation "N" => seedBundle G axes d order position copies

/-- Each grouped seed tile and directed channel retains its numbered deck-grid coordinates. -/
noncomputable def seedGeometry : GridShape N axes (d+1) :=
  ⟨Equiv.refl _,Equiv.refl _,fun _ => rfl,fun _ => rfl⟩

local notation "geom" => seedGeometry G d order position copies

/-- The integral lifts of the numbered tiles and the schedule's allowed generator on each
nonlocal directed channel. Grouping the external word retains this physical placement. -/
noncomputable def seedRoutes (table : (N).Tables K) : SiteRoutes (Pack.mk N table) (Cube D) (d+1) S.budget where
  origin := (geom).origin (factorEnum D).symm
  active a := decide ((geom).vertex ((N).src a) ≠ (geom).vertex ((N).dst a))
  step a ha := by
    refine ⟨liftDirection (factorEnum D) a.2,S.generators _ ?_ ?_⟩
    · intro one
      have reduced : DeckGrid.step axes (d+2) a.2 = 1 := by
        funext j
        have h := liftDirection_reduce (factorEnum D) a.2 (d+2) ((factorEnum D) j)
        simpa [one] using h.symm
      have h := of_decide_eq_true ha
      change a.1 ≠ a.1 * DeckGrid.step axes (d+2) a.2 at h
      exact h (by rw [reduced,mul_one])
    · intro i
      by_cases hi : (factorEnum D).symm i = a.2.1
      · right; simpa only [liftDirection,ite_eq_left hi] using a.2.2.property
      · left; simp only [liftDirection,ite_eq_right hi]
  aligned a _ := by
    rw [(geom).origin_reduction,(geom).origin_reduction]
    funext i
    change a.1 ((factorEnum D).symm i) * DeckGrid.step axes (d+2) a.2 ((factorEnum D).symm i) =
      a.1 ((factorEnum D).symm i) * (liftDirection (factorEnum D) a.2 i : Deck (d+2))
    rw [liftDirection_reduce]

/-- The reduced site on every stored route is the original grouped tile in the cube's factor order. -/
theorem seed_origin (table : (N).Tables K) (v : (N).Site) :
    reduceMove (d+1) ((seedRoutes S G d order position copies table).origin v) = GridShape.coordinate (factorEnum D).symm v :=
  (geom).origin_reduction (factorEnum D).symm v

/-- The actual seed has the same nonlocal widths and incidence potential as the physical grid
used by the decay estimates. The weight is independent of the choice of representation. -/
theorem seed_potential (F : Factory D K) (table : (N).Tables K) (weight : ℝ) :
    (seedRoutes S G d order position copies table).potential weight = ((geom).routes (factorEnum D).symm F table).potential weight := rfl

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryNormalizedBits

/-! # Chronological words of the native enriched pack history

Each outer history stores the ordered tuple of child choices and an inner
histogram for those exact children. Concatenating their words in circuit slot
order recovers every choice, including choices with equal terminal states.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open VPVNP.VerifierNetwork Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m start T : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
variable {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
variable {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
variable {deep : S.floor+1+S.drop*T ≤ start} (M : Machine deep good V w)

/-- The true inner count word on the active branch of the public outer epoch. -/
noncomputable def epochBits {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n) :
    (M.epoch n c).Index → Guess S start w n → Bool :=
  let same : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  ((M n hn).run c).word (M n hn).room ∘ Equiv.cast (congrArg ProfileSum.Index same)

theorem epochBits_injective {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n) :
    Function.Injective (M.epochBits hn c) := by
  unfold epochBits
  exact ((M n hn).run c).word_injective (M n hn).room |>.comp (Equiv.cast _).injective

variable (bottom : Admissible good 0)

/-- The joint guess assignment in tree order for the actual pack-history index. -/
noncomputable def packBits :
    (n : ℕ) → n ≤ T → (packHistory bottom M.epoch n).Index → Slot (fan S) (Guess S start w) n → Bool
  | 0, _, _, z => z.elim
  | n+1, hn, q, .inl (i,z) => packBits n (Nat.le_of_succ_le hn) (q.1 i) z
  | n+1, hn, q, .inr z => M.epochBits (Nat.lt_of_succ_le hn)
      (fun i => (packHistory bottom M.epoch n).term (q.1 i)) q.2 z

theorem packBits_injective (n : ℕ) (hn : n ≤ T) : Function.Injective (M.packBits bottom n hn) := by
  induction n with
  | zero => intro q q' _; exact Subsingleton.elim (α := PUnit) q q'
  | succ n ih =>
    rintro ⟨c,u⟩ ⟨d,v⟩ eq
    have hc : c = d := funext fun i =>
      ih (Nat.le_of_succ_le hn) (funext fun j => congrFun eq (.inl (i,j)))
    subst d
    have hu := M.epochBits_injective hn (fun i => (packHistory bottom M.epoch n).term (c i))
      (a₁ := u) (a₂ := v) (funext fun j => congrFun eq (.inr j))
    subst v
    rfl

private theorem term_cast {A : Type*} {p q : ProfileSum A} (h : p = q) (i : p.Index) :
    q.term (Equiv.cast (congrArg ProfileSum.Index h) i) = p.term i := by cases h; rfl

/-- Checking the native transcript accepts and reconstructs the state of the
same history at every subtree. -/
theorem packBits_correct {X : Type*} [Fintype X] (f : Frame X (W 0)) (x : X → Bool)
    (initial : f.eval x = bottom.val.words) (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index) :
    flag M.steps n hn (repeatLeaf (fan S) f n) x (M.packBits bottom n hn q) = true ∧
    output M.steps n hn (repeatLeaf (fan S) f n) x (M.packBits bottom n hn q) =
      ((packHistory bottom M.epoch n).term q).val.words := by
  induction n with
  | zero => exact ⟨flag_zero M.steps f x _, (output_zero M.steps f x _).trans initial⟩
  | succ n ih =>
    let h := Nat.lt_of_succ_le hn
    let c (i : Fin (fan S)) := (packHistory bottom M.epoch n).term (q.1 i)
    let y (i : Fin (fan S)) := output M.steps n h.le (repeatLeaf (fan S) f n) x (M.packBits bottom n h.le (q.1 i))
    have reps (i) : represents (good := good) n (y i) (c i) := (ih h.le (q.1 i)).2
    have same : M.epoch n c = (M n h).choice c := dite_eq_left h
    let j := Equiv.cast (congrArg ProfileSum.Index same) q.2
    have root := (M.correct.valid n h c y (M.epochBits h c q.2) reps).mpr ⟨j,rfl⟩
    have next := M.correct.next n h c y (M.epochBits h c q.2) j reps rfl
    refine ⟨(flag_succ M.steps n hn _ x _).mpr ⟨fun i => (ih h.le (q.1 i)).1,root⟩,?_⟩
    exact (funext (output_succ M.steps n hn _ x _)).trans
      (next.trans (congrArg (fun a : Admissible good (n+1) => a.val.words) (term_cast same q.2)))

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkHistogram

/-! # Work operands from the actual named histogram guess

The total count used by the origin and terminal programs is the sum of the
selected histogram. The individual paid counts are already wires of the
branch encoder. No new matched-count advice is required.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing ParseBatchSort VPVNP.VerifierNetwork Word Shortening Epoch Cover
open PackedHistoryCircuit.Normalized
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0058 (totalExpr total_fits total_value total_nodes)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0199 (zero zero_size)
open scoped Classical

variable {S σ : Type*} [Fintype S] [Fintype σ] {count w : ℕ} (hist : Frame σ (S × Fin count × Fin w))

private noncomputable def optional (z : S × Option (Fin count) × Fin w) : (S × Fin count × Fin w) ⊕ Unit :=
  match z.2.1 with
  | none => .inr ()
  | some i => .inl (z.1,i,z.2.2)

/-- Recover the matched total and every paid multiplicity from the shared
physical guess columns. The total needs only the width of the accepted word. -/
theorem exists_counts :
    ∃ f : Frame σ (S × Option (Fin count) × Fin w), f.size ≤ hist.size + 2 +
      Fintype.card S*(2*count+1)*(100*(w+1)^2) ∧
      ∀ x a, let h := fun i => value (fun j => hist.eval x (a,i,j))
        (∑ i, h i) < 2^w → ∀ i : Option (Fin count),
          value (fun j => f.eval x (a,i,j)) = i.elim (∑ t, h t) h := by
  let src := (parallelFrame hist zero).select optional
  let expr := totalExpr (List.finRange count)
  obtain ⟨sum,hs,hf⟩ := exists_words (Frame.initial (id : S × Option (Fin count) × Fin w → _)) id (fun _ => expr)
  let pick (z : S × Option (Fin count) × Fin w) : (S × Option (Fin count) × Fin w) ⊕ (S × Fin w) :=
    z.2.1.elim (.inr (z.1,z.2.2)) (fun _ => .inl z)
  let f := (sum.withInput.select pick).subst src
  have hsrc : src.size ≤ hist.size+1 := by
    simpa only [src,Frame.select_size,parallelFrame_size] using Nat.add_le_add_left (zero_size (σ := σ)) hist.size
  have cost : sum.size ≤ 1 + Fintype.card S*(2*count+1)*(100*(w+1)^2) := by simpa [expr,total_nodes] using hs
  refine ⟨f,?_,?_⟩
  · simp only [f,Frame.subst_size,Frame.select_size,Frame.withInput_size]
    omega
  · intro x a h fit i
    cases i with
    | some i => simp [f,pick,src,optional,h]
    | none =>
      let env := fun i => value (fun j => src.eval x (a,i,j))
      have he (i : Fin count) : env (some i) = h i := by simp [env,h,src,optional]
      have hsum : ((List.finRange count).map (env ∘ some)).sum = ∑ t,h t := by
        rw [← List.ofFn_id,List.map_ofFn,List.sum_ofFn]
        exact Finset.sum_congr rfl fun i _ => he i
      have hg := hf (src.eval x) a
      simp only [Frame.initial_eval,id_eq] at hg
      have hh := hg (total_fits env _ (hsum.trans_lt fit))
      simpa only [f,pick,Frame.subst_eval,Frame.select_eval,Option.elim_none,Frame.withInput_eval_inr]
        using hh.trans ((total_value env _).trans hsum)

variable {D m k lev old : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {I B P : Type} [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I old}
variable (s : Stage m B lev child) (room : ∀ a, s.matched a < 2^w) (q : s.Index e)

/-- On the selected real histogram, the sum gate reads the matched count and
each paid template reads its own multiplicity. -/
theorem named_counts {src : Frame σ (((I → Deck (lev+1)) × B) × Fin e.count × Fin w)} {x : σ → Bool}
    (read : src.eval x = NamedReceipt.word s room q)
    (f : Frame σ (((I → Deck (lev+1)) × B) × Option (Fin e.count) × Fin w))
    (hf : ∀ a, let h := fun i => value (fun j => src.eval x (a,i,j))
      (∑ i, h i) < 2^w → ∀ t : Option (Fin e.count), value (fun j => f.eval x (a,t,j)) = t.elim (∑ i, h i) h) :
    ∀ a (t : Option (Fin e.count)), value (fun j => f.eval x (a,t,j)) = t.elim (s.matched a) (q a).val := by
  intro a t
  have h (i : Fin e.count) : value (fun j => src.eval x (a,i,j)) = (q a).val i := by
    rw [read]
    exact (NamedReceipt.word_value s room q a i).symm
  have ht : ∑ i, (q a).val i = s.matched a := (profile_iff_total (q a).val).mp (q a).property
  have hh := hf a
  dsimp only at hh
  simp only [h,ht] at hh
  exact hh (room a) t

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryPrivateModels

/-! # Field models on the actual site-program lineage

The local values and the observation fibers live on the very same program.
A normalized stage installs its ordered interval rows and true birth programs.
The public rectangular row numbers preserve every child input on the next
dense save.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening

/-- All physical site factors equal the contraction of their current private
programs, interpreted with the actual signed field entries. -/
def Site.Programs.FieldModels {D ne np : ℕ} {K : Type*} [Field K] {P : Type*} [Fintype P] {bits : P → ℕ}
    (p : Pack D P bits K) (rows : p.layout.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (programs : Site.Programs p.layout) (values : ℕ → K) : Prop :=
  ∀ v, (programs v).program.Local ∧
    (programs v).program.Models p.layout rows ports v (programs v).size (fieldWeight values) p.table

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.Stage

open Crossing Shortening Shortening.PublicParallel Cover Epoch Epoch.Round Packing Packing.Inherited
open scoped Classical

variable {D m k d d' E np ns ne : ℕ} [NeZero D] {K P I B : Type} [Field K]
    [Fintype P] [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (e : PaidIdentity K D m) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    (rows : ∀ j, (child j).pack.layout.Edge ↪ Fin E) (portID : P ↪ Fin np)
    (hcap : s.rowCount = k*E) (hslot : ∀ z, (s.slot z).val = (parallelName rows z).val)
    (siteID : (s.result e q).pack.layout.Site ↪ Fin ns) (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (seed : ((I → Deck (d'+1)) × B) → ℕ) (number : e.Entry → ℕ)
    (values : ℕ → K) (paid : ∀ i, values (number i) = e.entry i)
    (children : ∀ i, Site.Programs.FieldModels (child i).pack (rows i) portID (old i) values)

local notation3 "nextPorts" => Parallel.portRows k portID
local notation3 "oldRows" => CutCircuit.denseRows (raw child).layout s.slot
local notation3 "actualCuts" => fun v => Layer.orderedCuts s.input oldRows nextPorts v e s.label s.perm seed s.orient (0,false) q edgeID
local notation3 "private₀" => s.privatePrograms e q old siteID edgeID nextPorts seed number
local notation3 "prog₀" => fun i v => (old i v).program

/-- The site belonging to the lineage object is the actual executable installed program. -/
theorem privatePrograms_installed (v : (s.result e q).pack.layout.Site) :
    (private₀ v).program =
      roundSites e s.input s.label s.perm s.orient (0,false) q seed number siteID edgeID nextPorts
        (fun v => (old v.1 v.2).program) actualCuts v := by
  cases v <;> rfl

include hcap hslot paid children in
/-- Every site of this branch has its exact field model on the program whose entire
birth-to-current observation fiber is retained by the history. -/
theorem privatePrograms_models :
    Site.Programs.FieldModels (s.result e q).pack edgeID nextPorts private₀ values := by
  intro v
  have hl := s.installed_local portID prog₀ (fun i v => (old i v).size) e q seed number siteID edgeID
    (fun i v => (children i v).1) v
  have hm := s.installed_models rows portID hcap hslot prog₀ (fun i v => (old i v).size) values
    (fun i v => (children i v).2) e q seed number paid siteID edgeID (fun i v => (children i v).1) v
  cases v <;> exact ⟨hl,hm⟩

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenRowCapacity

/-! # Physical row counts of the immutable public tape

The retained endpoint fragments, terminal hooks, paid birth tables and
subdivision records have fixed finite schemas. Even on inactive slots their
combined row and scalar arities are linear in the actual sewn rectangle.
The one-copy private descriptor is stored through its fixed reference fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Shortening Shortening.StaticRows Shortening.PublicCapacity Crossing BankJoint
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The two sparse geometry dimensions whose occupied/empty bands both persist. -/
def physicalRows (s : Shape) := s.sites+s.edges

/-- The old site and cable rectangles survive every physical replacement. -/
theorem retained_le_sewn (s : Shape) (seeds : ℕ) : physicalRows s ≤ physicalRows (s.sew e seeds) := by
  change s.sites+s.edges ≤ siteCapacity e s.sites seeds+edgeCapacity e s.edges seeds
  rw [edgeCapacity_eq]
  unfold siteCapacity
  have cap : s.edges ≤ 3*(2*D+1)*s.edges := Nat.le_mul_of_pos_left _ (by positivity)
  omega

/-- Physical site/cable rows never disappear at the initial geodesic subdivision. -/
theorem retained_le_subdivided (s : Shape) (extra : ℕ) : physicalRows s ≤ physicalRows (s.subdivide extra) := by
  simp only [physicalRows,Shape.subdivide]
  nlinarith

/-- The parallel presentation has exactly one complete physical rectangle per child. -/
theorem parallel_physicalRows (s : Shape) (k : ℕ) : physicalRows (s.parallel k) = k*physicalRows s := by
  simp [physicalRows,Shape.parallel,Nat.mul_add]

/-- Actual fixed main birth rows at one seed, including paid sites and terminals. -/
noncomputable def mainRows (first : Fin D × Bool) :=
  ∑ v : TemplateSite e, (rows e first v).length

/-- Exact number of frozen paid/main rows in a whole geometric seed directory. -/
theorem main_card (first : Fin D × Bool) (A : Type*) [Fintype A] :
    Fintype.card (Birth.Row e first A) = Fintype.card A*mainRows e first := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mainRows,Nat.cast_id]

/-- The complete fresh combining record rectangle attached at this node. -/
noncomputable abbrev RoundRows (first : Fin D × Bool) (A : Type*) (old np : ℕ) :=
  Layer.Row old D np ⊕ (Birth.Row e first A ⊕ InheritedHook.Row old D)

/-- The actual payload pin rectangle, with immutable bit widths at the producing node. -/
noncomputable abbrev RoundData (first : Fin D × Bool) (A : Type*) (old np w : ℕ) :=
  (Layer.Row old D np × Fin 9 × Fin w) ⊕ ((A × Output e first × Fin w) ⊕ (InheritedHook.Row old D × Fin 9 × Fin w))

/-- Fixed multiplier for the physical row and scalar counts of a combining node. -/
noncomputable def roundSlots (first : Fin D × Bool) := 9*(6*D+3)+mainRows e first+Fintype.card (Output e first)+1

private theorem stage_capacity (old : Shape) (seeds : ℕ) :
    old.sites ≤ physicalRows (old.sew e seeds) ∧ old.edges ≤ physicalRows (old.sew e seeds) ∧
      seeds ≤ physicalRows (old.sew e seeds) := by
  have retains := retained_le_sewn e old seeds
  have templates : 1 ≤ Fintype.card (TemplateSite e) := Fintype.card_pos
  have bound := Nat.le_mul_of_pos_right seeds templates
  change _ ≤ siteCapacity e old.sites seeds+edgeCapacity e old.edges seeds ∧
    _ ≤ siteCapacity e old.sites seeds+edgeCapacity e old.edges seeds ∧
    _ ≤ siteCapacity e old.sites seeds+edgeCapacity e old.edges seeds
  change old.sites+old.edges ≤ siteCapacity e old.sites seeds+edgeCapacity e old.edges seeds at retains
  unfold siteCapacity at *
  omega

/-- Bound both reserved row slots and payload-bit pins for the actual retained
commands, main template packets and hook commands on this physical step. -/
theorem round_cards (first : Fin D × Bool) (old : Shape) (np w seeds : ℕ) (A : Type*) [Fintype A]
    (ports : np ≤ old.sites) (arity : Fintype.card A = seeds) :
    Fintype.card (RoundRows e first A old.edges np) ≤ roundSlots e first*physicalRows (old.sew e seeds) ∧
    Fintype.card (RoundData e first A old.edges np w) ≤ roundSlots e first*physicalRows (old.sew e seeds)*w := by
  let R := physicalRows (old.sew e seeds)
  obtain ⟨site,edge,seed⟩ := stage_capacity e old seeds
  have ports' : np ≤ R := ports.trans site
  have inherit : Fintype.card (Layer.Row old.edges D np) ≤ (4*D+3)*R := by
    simp only [Layer.Row,Shortening.SeedIntervals.Band,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_option,Fintype.card_bool]
    nlinarith only [ports',Nat.mul_le_mul_right (D*2+1) edge]
  have hook : Fintype.card (InheritedHook.Row old.edges D) ≤ 2*D*R := by
    simp only [InheritedHook.Row,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    nlinarith only [Nat.mul_le_mul_right D edge]
  have main := Nat.mul_le_mul_right (mainRows e first) seed
  have data := Nat.mul_le_mul_right (Fintype.card (Output e first)) seed
  change seeds * mainRows e first ≤ R * mainRows e first at main
  change seeds * Fintype.card (Output e first) ≤ R * Fintype.card (Output e first) at data
  constructor
  · simp only [Layer.Row,InheritedHook.Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at inherit hook
    simp only [RoundRows,main_card,arity,Layer.Row,InheritedHook.Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    unfold roundSlots
    change _ ≤ _*R
    nlinarith only [inherit,hook,main]
  · simp only [RoundData,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,arity]
    have count : Fintype.card (Layer.Row old.edges D np)*9 + seeds*Fintype.card (Output e first) +
        Fintype.card (InheritedHook.Row old.edges D)*9 ≤ roundSlots e first*R := by
      unfold roundSlots
      nlinarith only [inherit,hook,data]
    apply (le_of_eq (by simp only [Layer.Row,InheritedHook.Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]; ring) : _ ≤ (Fintype.card (Layer.Row old.edges D np)*9 + seeds*Fintype.card (Output e first) +
      Fintype.card (InheritedHook.Row old.edges D)*9)*w).trans (Nat.mul_le_mul_right _ count)

/-- Number of endpoint, port and relay rows inserted by the actual subdivision. -/
theorem subdivision_card (s : Shape) (np extra : ℕ) (ports : np ≤ s.sites) :
    Fintype.card (Subdivision.Gates.Row s.edges np extra) ≤ 2*physicalRows (s.subdivide extra) := by
  simp only [Subdivision.Gates.Row,Subdivision.Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,physicalRows,Shape.subdivide]
  nlinarith only [ports]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSubdivisionCharges

/-! # Regional load of the actual private programs installed by subdivision

The geometric subdivision count reserves the prior program at every retained site
and one empty box at every relay. This bound also pays for the public equality rows
and the private work tapes used to implement these boxes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Cover Crossing Shortening InheritedBank CellAddresses
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m)
    (newID : (N.subdivide routes).Edge ↪ Fin n) (portID : P ↪ Fin np)
local notation "G" => N.subdivide routes

set_option maxRecDepth 4096 in
/-- One serialized equality, its guard, and the two packet count prefixes. The
relay has neither private choices nor factor visits in its intrinsic program. -/
theorem relay_charges (j : (e : N.Edge) × Fin (routes.interior e)) :
    (relaySite N routes newID portID j).staticNodes = 1036 ∧
    (relaySite N routes newID portID j).expandedLoad = 0 := ⟨rfl,rfl⟩

private theorem input_rows (ex : Bool) (prior payload : N.Site → ℕ) (v : N.Site) :
    Fintype.card (Incident N v) + Fintype.card (Attached N v) ≤
      localRecords N ex prior payload (fun u => u = v) := by
  let equiv : Incident N v ≃ {c : N.Edge // True ∧ (N.src c = v ∨ N.dst c = v)} :=
    Equiv.subtypeEquivRight fun _ => ⟨fun h => ⟨trivial,h⟩,And.right⟩
  rw [Fintype.card_congr equiv]
  have h := tieRows_le N ex prior payload (fun _ => True) v
  unfold tieRows at h
  convert! h using 1
  congr! 2

/-- The raw physical subdivision charge at an old site equals that of the
original site, counting both endpoint records of a loop. -/
theorem raw_records_original (ex : Bool) (prior payload : N.Site → ℕ) (v : N.Site) :
    localRecords G ex (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) (fun u => u = .inl v) =
      localRecords N ex prior payload (fun u => u = v) := by
  let test : (G).Site → Prop := Sum.elim (fun u => u = v) (fun _ => False)
  have eq : test = fun u => u = .inl v := by
    funext u
    apply propext
    rcases u with u | j
    · exact ⟨congrArg Sum.inl, Sum.inl.inj⟩
    · exact ⟨False.elim,fun h => by cases h⟩
  rw [←eq]
  simpa [test] using subdivision_records_eq N routes ex prior payload test

/-- Uniform charge on any tile region of the actual installed endpoint and relay
programs. The constant covers the equality packet and guard and, in expanded
mode, the forced old incidence suffix. -/
theorem privatePrograms_load_le (old : Site.Programs N) (prior payload : N.Site → ℕ)
    (cap : ∀ v, (old v).program.staticNodes ≤ prior v ∧ (old v).program.expandedLoad ≤ payload v)
    (ex : Bool) (test : (G).Site → Prop) :
    let next := subdividePrivatePrograms N routes oldID newID portID old
    localRecords G ex (fun v => (next v).program.staticNodes) (fun v => (next v).program.expandedLoad) test ≤
      1040 * localRecords G ex (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) test := by
  intro next
  let hist : (G).Site → ℕ := Sum.elim prior (fun _ => 0)
  let data : (G).Site → ℕ := Sum.elim payload (fun _ => 0)
  let pub := fun v => (next v).program.staticNodes
  let work := fun v => (next v).program.expandedLoad
  apply localRecords_of_singletons G ex hist data pub work
  intro v
  let M := localRecords G ex hist data (fun u => u = v)
  have hM : 1 ≤ M := one_le_siteRecords G ex hist data v
  have hx := exchange_site_records G ex hist data pub work v
  change _ + boxCost ex (hist v) (data v) = M + boxCost ex (pub v) (work v) at hx
  change _ ≤ 1040 * M
  rcases v with v | j
  · have hc := original_program_charges N routes v oldID newID portID (old v).program
    have hs : pub (.inl v) ≤ prior v + 1034 * (Fintype.card (Incident N v) + Fintype.card (Attached N v)) :=
      hc.1.trans (Nat.add_le_add_right (cap v).1 _)
    have he : work (.inl v) ≤ payload v + incoming N v := by
      change (originalProgram N routes v oldID newID portID (old v).program).expandedLoad ≤ _
      rw [hc.2, (old v).size]
      exact Nat.add_le_add_right (cap v).2 _
    have hm := raw_records_original N routes ex prior payload v
    change M = _ at hm
    have hr := (input_rows N ex prior payload v).trans hm.symm.le
    cases ex with
    | false =>
      change _ + (prior v + 1) = M + (pub (.inl v) + 1) at hx
      omega
    | true =>
      have hin : incoming N v ≤ M := (wireCapacity_le N id v prior payload).trans hm.symm.le
      change _ + (prior v + (1 + payload v)) = M + (pub (.inl v) + (1 + work (.inl v))) at hx
      omega
  · have hs : pub (.inr j) = 1036 := (relay_charges N routes newID portID j).1
    have he : work (.inr j) = 0 := (relay_charges N routes newID portID j).2
    cases ex with
    | false =>
      change _ + 1 = M + (pub (.inr j) + 1) at hx
      omega
    | true =>
      change _ + 1 = M + (pub (.inr j) + (1 + work (.inr j))) at hx
      omega

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenBirthOwner

/-! # Live and owner pins of the frozen main birth rows

Each native seed slot has a constant true enable and its actual stable physical
owner number. The payload side reuses the public packet word frame without
duplicating its gates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Birth

open Shortening.StaticRows Crossing ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork BankJoint
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)
    {S σ : Type*} [Fintype S] [Fintype σ] {n d w : ℕ} (seed : S ↪ Fin n) (old : ℕ)
    (packet : Frame σ (S × Output e first × Fin w))

/-- Integer owner in the physical rectangular site directory. -/
noncomputable def slot (z : S × TemplateSite e) : Fin (siteCapacity e old n) := siteSlot e old (seed z.1) z.2

/-- The fixed owner key and its shared always-live flag. -/
private noncomputable def literal (r : Row e first S) : Unit ⊕ Fin d → Bool
  | .inl _ => true
  | .inr b => (numberWords d).symm ⟨(slot e seed old r.1).val % 2^d,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ b

/-- Compiled immutable owner words and the original public packet bits. -/
noncomputable def frame : Frame σ (Pins (Row e first S) (S × Output e first × Fin w) d) :=
  let keys := (Frame.initial (id : σ → σ)).step fun r : Row e first S × (Unit ⊕ Fin d) =>
    .const (literal e first seed old r.1 r.2)
  parallelFrame keys packet

/-- Owner pins cost one constant gate per flag and per key bit. -/
theorem frame_size : (frame (d := d) e first seed old packet).size ≤
    Fintype.card (Row e first S)*(1+d)+packet.size := by
  have h := Frame.step_size_le (Frame.initial (id : σ → σ))
    (fun r : Row e first S × (Unit ⊕ Fin d) => StatementCircuit.Expr.const (literal e first seed old r.1 r.2))
    1 (fun _ => le_rfl)
  simp only [Frame.initial_size,zero_add,Fintype.card_prod,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,mul_one] at h
  unfold frame
  rw [parallelFrame_size]
  exact Nat.add_le_add_right h _

/-- Every represented main row is enabled, including repeated zero-copy boxes. -/
theorem active (x : σ → Bool) (r : Row e first S) :
    (frame (d := d) e first seed old packet).eval x (.inl (r,.inl ())) = true := by
  simp [frame,literal,StatementCircuit.Expr.eval]

/-- The owner circuit names the exact public site, with no truncation at the chosen key width. -/
theorem owner_value (fit : siteCapacity e old n ≤ 2^d) (x : σ → Bool) (r : Row e first S) :
    owner ((frame (d := d) e first seed old packet).eval x) r = (slot e seed old r.1).val := by
  have h := (slot e seed old r.1).isLt.trans_le fit
  simp [owner,frame,literal,StatementCircuit.Expr.eval,Nat.mod_eq_of_lt h]
  exact value_encode ⟨(slot e seed old r.1).val,h⟩

/-- The public packet's scalar bits are forwarded directly to the immutable tape. -/
theorem payload (x : σ → Bool) (z : S × Output e first × Fin w) :
    (frame (d := d) e first seed old packet).eval x (.inr z) = packet.eval x z :=
  parallelFrame_eval_inr ..

end Packing.Inherited.FrozenTape.Birth

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedHookFrame

/-! # Executing the full rectangular immutable hook packet

The matched-count join, the clipped interval words, and the destination wire
view are shared across all scalar operands. The public output includes the
successor occupancy bit, destination site address, and all nine words of the
actual sparse equality command.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile BankSite BankJoint BankCircuit BankPacket CellSparse Word
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n old sites np C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))

/-- Shared numeric input vector of every potential clipped-hook packet. -/
noncomputable def operands : Frame σ (Row old D × Arg × Fin w) :=
  let joined := parallelFrame (matched e seed F counts) (parallelFrame cut (Views.frame F))
  joined.select fun (t : Row old D × Arg × Fin w) =>
    let r := t.1
    let j := t.2.2
    let b : Band D := some (r.2.1,true)
    match t.2.1 with
    | .matched => .inl (r,j)
    | .span => .inr (.inl ((r.1,b),.span,j))
    | .ordinal => .inr (.inl ((r.1,b),.ordinal,j))
    | .wire => .inr (.inr (.inl (.inl (.inr (candidate e (n := n) r))),j))

omit [NeZero D] in
/-- The live cut and virtual address passes occur once in the hook operand frame. -/
theorem operands_size : (operands e seed F counts cut).size =
    (matched e seed F counts).size+cut.size+(Views.frame F).size := by
  simp [operands,parallelFrame_size,Nat.add_assoc]

/-- One scalar expression in the nine-word native payload. -/
noncomputable def wordExpr (j : Fin 9) : WidthExpr Arg :=
  (code e).words[j.val]'(j.isLt.trans_eq (code_length e).symm)

omit [NeZero D] in
/-- Reading the nine expression values produces the native serialized equality in order. -/
theorem wordExpr_value (x : Arg → ℕ) (j : Fin 9) :
    (wordExpr e j).eval x = (Packet.record ((code e).read x))[j.val]?.getD 0 := by
  rw [← RecordCode.words_eval]
  simp [wordExpr,j.isLt.trans_eq (code_length e).symm]

/-- The enable bit, destination site pointer, and nine words of one live hook packet. -/
abbrev Column (d w : ℕ) := Unit ⊕ (Fin d ⊕ (Fin 9 × Fin w))

variable (occupied : Fin (edgeCapacity e old n) → σ)

omit [NeZero D] in
/-- Emit all hook packets for all live branches using one gate list chosen only
from the static input pins. Disabled candidates retain an explicit zero enable. -/
theorem exists_frame :
    ∃ f : Frame σ (Row old D × Column d w), f.size ≤ (operands e seed F counts cut).size+1+
      Fintype.card (Row old D)*(nodes e*(100*(w+1)^2)) ∧
    ∀ x r, f.eval x (r,.inl ()) = x (occupied (candidate e (n := n) r)) ∧
      (∀ j, f.eval x (r,.inr (.inl j)) = x (F.ptr (.inl (.inr (candidate e (n := n) r))) j)) ∧
      ∀ j : Fin 9, let input := fun i => value (fun l => (operands e seed F counts cut).eval x (r,i,l))
        (wordExpr e j).Fits w input →
          value (fun l => f.eval x (r,.inr (.inr (j,l)))) = (Packet.record ((code e).read input))[j.val]?.getD 0 := by
  let source := operands e seed F counts cut
  let leaf (t : Row old D × Fin 9) := ((wordExpr e t.2).frame w).subst
    (Frame.initial (fun i : Arg × Fin w => (t.1,i)))
  obtain ⟨joint,hs,he⟩ := exists_parallelFrames leaf
  let payload := joint.subst source
  let flags : Frame σ (Row old D × (Unit ⊕ Fin d)) := Frame.initial fun t => t.2.elim
    (fun _ => occupied (candidate e (n := n) t.1)) (fun j => F.ptr (.inl (.inr (candidate e (n := n) t.1))) j)
  let pins (t : Row old D × Column d w) : (Row old D × (Unit ⊕ Fin d)) ⊕ (Σ _ : Row old D × Fin 9, Fin w) :=
    match t.2 with
    | .inl u => .inl (t.1,.inl u)
    | .inr (.inl j) => .inl (t.1,.inr j)
    | .inr (.inr (k,j)) => .inr ⟨(t.1,k),j⟩
  let out := (parallelFrame flags payload).select pins
  refine ⟨out,?_,fun x r => ⟨?_,?_,?_⟩⟩
  · have hl (t : Row old D × Fin 9) : (leaf t).size ≤ (wordExpr e t.2).nodes*(100*(w+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (wordExpr e t.2).frame_size w
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun t _ => hl t
    have hn : (∑ t : Row old D × Fin 9,(wordExpr e t.2).nodes*(100*(w+1)^2)) =
        Fintype.card (Row old D)*(nodes e*(100*(w+1)^2)) := by
      rw [Fintype.sum_prod_type]
      change (∑ _ : Row old D, ∑ j : Fin 9,(wordExpr e j).nodes*(100*(w+1)^2)) = _
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.sum_mul]
      rfl
    rw [hn] at hsum
    simp only [out,Frame.select_size,parallelFrame_size,flags,Frame.initial_size,payload,Frame.subst_size,zero_add,source]
    omega
  · simp [out,pins,flags]
  · intro j
    simp [out,pins,flags]
  · intro j input hfit
    let localBits := fun i : Arg × Fin w => source.eval x (r,i)
    have hv : (fun l => out.eval x (r,.inr (.inr (j,l)))) = ((wordExpr e j).frame w).eval localBits := by
      funext l
      simp [out,pins,payload,he,leaf,localBits]
      congr 1
      funext i
      simp
    rw [hv]
    exact ((wordExpr e j).frame_value w localBits hfit).trans (wordExpr_value e input j)

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end
