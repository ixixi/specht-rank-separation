module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0204
public import OAI.Computability.BorderVNP.PlaneProof.S0118
public import OAI.Computability.BorderVNP.PlaneProof.S0143
public import OAI.Computability.BorderVNP.PlaneProof.S0170
public import OAI.Computability.BorderVNP.PlaneProof.S0019
public import OAI.Computability.BorderVNP.PlaneProof.S0161
public import OAI.Computability.BorderVNP.PlaneProof.S0109
public import OAI.Computability.BorderVNP.PlaneProof.S0178
public import OAI.Computability.BorderVNP.PlaneProof.S0205

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalInitialGridBundle

/-! # The initial repeated public grid of the shortening history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Diagonal.CellEntries Shortening
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    {G J : Type} [Group G] [Fintype G] [Fintype J]
    {place : N.Site → G} {step : J → G} {invStep : ∀ j, ∃ k, step k = (step j)⁻¹} {k h : ℕ}
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (r : Routed N place step invStep k h) (unit : ∀ e, N.width e ≤ 1)
    {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)} (sites : PowerSites Team Param Gadget b N tags)
    {copies : ℕ} (z : Fin copies → PrivateAssignments position r)

/-- A separate hidden fine assignment in each slice of the repeated public grid.
Each copy retains all its original unary occurrences. -/
noncomputable def privateBundleWords :
    PowerWords (Fin copies × Team) Param Gadget b
      ((N.cayleyGrid place position step (cableWidth G k h)).repeatGrid copies)
      (repeatedTags (fun i => privateGridTags position r unit tags (z i))) :=
  PowerWords.repeated _ fun i => privateGridWords position r unit sites (z i)

/-- The public cell of a fine unary occurrence is the same on every grid slice. -/
theorem privateBundleWords_site (w : PowerSlot (Fin copies × Team) Param b) :
    (privateBundleWords position r unit sites z).site w = place (sites.site (w.1.2,w.2)) := rfl

omit [Fintype Param] in
/-- The complete bottom bundle sums one hidden assignment per copy, on top
of its public repeated-width cable words, to recover the exact product of
the fine batch tensors on all copy-indexed external ports. -/
theorem sum_privateBundle_value [CommSemiring E] (values : Gadget → E)
    (x : Ports (fun p : Fin copies × P => bits p.2)) :
    (∑ z : Fin copies → PrivateAssignments position r,
      ((N.cayleyGrid place position step (cableWidth G k h)).repeatGrid copies).value
        (fun v a y => interpret values (repeatedTags (fun i => privateGridTags position r unit tags (z i)) v a y)) x) =
      ∏ i, N.value (fun v a y => interpret values (tags v a y)) (fun p => x (i,p)) := by
  simp_rw [value_repeatedTags]
  symm
  calc
    _ = ∏ i, ∑ z : PrivateAssignments position r,
        (N.cayleyGrid place position step (cableWidth G k h)).value
          (fun v a y => interpret values (privateGridTags position r unit tags z v a y)) (fun p => x (i,p)) :=
      Finset.prod_congr rfl fun _ _ => (sum_privateGrid_value position r unit values _).symm
    _ = _ := Fintype.prod_sum _

include r unit sites in
/-- The seed of the packing history with its finite hidden term type. Its
local tags serve in every coefficient ring and for every external input. -/
theorem exists_privateBundle_terms (copies : ℕ) :
    let M := (N.cayleyGrid place position step (cableWidth G k h)).repeatGrid copies
    ∃ (Hidden : Type) (_ : Fintype Hidden) (term : Hidden → M.Tables (Entry Param Gadget)),
      (∀ z, Nonempty (PowerWords (Fin copies × Team) Param Gadget b M (term z))) ∧
      ∀ (E : Type*) [CommSemiring E] (values : Gadget → E) (x : Ports (fun p : Fin copies × P => bits p.2)),
        (∑ z, M.value (fun v a y => interpret values (term z v a y)) x) =
          ∏ i, N.value (fun v a y => interpret values (tags v a y)) (fun p => x (i,p)) := by
  refine ⟨Fin copies → PrivateAssignments position r, inferInstance,
    fun z => repeatedTags (fun i => privateGridTags position r unit tags (z i)), ?_, ?_⟩
  · exact fun z => ⟨privateBundleWords position r unit sites z⟩
  · intro E _ values x
    have hh := sum_privateBundle_value (tags := tags) position r unit values x
    exact (Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl).trans hh

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridPublic

/-! # A public width and topology independent of the batch network

The public input ordinal fixes each external leaf's tile. A vertex budget suffices
to select a common capacity for all neighbor cables and all batch realizations
of this size, including networks with different private vertex counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Finset
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} {G J : Type} [Group G] [Fintype G] [Fintype J]
variable (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (step : J → G)
variable {n : ℕ} (input : P ≃ Fin n) (order : Fin (Fintype.card G) ≃ G)

/-- Public endpoint-multiplicity budget depending only on the number of slots, the
host size and a common upper bound on the number of fine vertices. -/
def endpointBudget (n s V : ℕ) := 3 * (blockWidth n V + blockWidth s V)

/-- The public grid and external port directory are reconstructed without a fine
network, a choice of private routes, or any of its table entries. -/
def publicGrid (bits : P → ℕ) (s h : ℕ) : Network D P bits where
  Site := G
  Edge := G × J
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src q := q.1
  dst q := q.1 * step q.2
  width _ := cableWidth G (endpointBudget n s (Fintype.card G)) h
  attach p := order (leafSlot (Fintype.card_pos (α := G)) n (input p)).1
  position g := (position g).val
  in_ball g := (position g).property

variable (N : Network D P bits) (inject : Function.Injective N.attach)

/-- The upper bound on the number of fine sites covers the actual number of internal
sites, including when some public blocks are empty. -/
theorem initialLoad_le {s : ℕ} (hv : Fintype.card N.Site ≤ s) :
    N.initialLoad input G ≤ endpointBudget n s (Fintype.card G) := by
  have ht := (Fintype.card_le_of_injective (fun x : N.OtherSite => x.val) Subtype.val_injective).trans hv
  have hh := (gc_mul_ceilDiv (Fintype.card_pos (α := G))).monotone_l ht
  exact Nat.mul_le_mul_left 3 (Nat.add_le_add_left hh _)

omit [Fintype J] in
/-- The private routing certifies the prescribed public cap even when its fine network
uses fewer sites than allowed by the public vertex budget. -/
theorem routed_public (invStep : ∀ j, ∃ k, step k = (step j)⁻¹) {s h : ℕ}
    (hv : Fintype.card N.Site ≤ s)
    (degree : ∀ v, (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card ≤ 3)
    (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    Nonempty (Routed N (N.initialPlace input inject order) step invStep
      (endpointBudget n s (Fintype.card G)) h) := by
  obtain ⟨r⟩ := N.routed_initial step invStep input inject order degree short
  refine ⟨r.walk,fun g => (r.visits g).trans ?_⟩
  have hh := initialLoad_le (G := G) input N hv
  unfold cableWidth
  gcongr

/-- Exposing just the canonical neighbor and leaf names gives exactly this public
layout. Only the private site tables depend on the actual fine circuit. -/
theorem grid_eq_public (s h : ℕ) :
    N.cayleyGrid (N.initialPlace input inject order) position step
      (cableWidth G (endpointBudget n s (Fintype.card G)) h) =
        publicGrid position step input order bits s h := by
  unfold Network.cayleyGrid Network.uniformGrid publicGrid
  congr 1
  funext p
  exact N.initialPlace_attach input inject order p

include inject in
/-- Any bounded-volume degree-three bit network is realized on the common public grid.
One local table per cell works simultaneously for every external input. -/
theorem public_tables {R : Type*} [CommSemiring R] (invStep : ∀ j, ∃ k, step k = (step j)⁻¹)
    {s h : ℕ} (hv : Fintype.card N.Site ≤ s) (unit : ∀ e, N.width e ≤ 1)
    (degree : ∀ v, (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card ≤ 3)
    (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) (table : N.Tables R) :
    ∃ t : (publicGrid position step input order bits s h).Tables R, ∀ x,
      (publicGrid position step input order bits s h).value t x = N.value table x := by
  obtain ⟨r⟩ := routed_public step input order N inject invStep hv degree short
  rw [← grid_eq_public position step input order N inject]
  exact exists_tables position r unit table

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTaggedHistory

/-!
# Replaying a fixed physical adaptive history on independently conditioned leaves

The public system selects a joint profile from the child layouts. The private
leaf assignments and the power-word data change the table at each node only.
All sums below use the very same dependent histogram indices as the physical
program, including branches whose interpreted contribution happens to vanish.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Replay

open Crossing Shortening Adaptive Packing PlacedStep
open scoped BigOperators Classical

universe u

variable {k steps exp D m : ℕ} [NeZero D] {I P Team Param Gadget E : Type}
    [Fintype I] [Fintype Team] [Fintype Param] [Field E]
    {bits : P → ℕ} {A : ℕ → Type u} {B : Fin steps → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ} {e : PaidIdentity E D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) E I (depth n)}

/-- The batch type of a node consists of the child index followed by its
previous batch type. Its enumeration matches the real parallel composition. -/
@[instance_reducible] def batchFinite (k : ℕ) (T : Type) [Fintype T] : (n : ℕ) → Fintype (Port k T n)
  | 0 => inferInstanceAs (Fintype T)
  | n+1 =>
    letI : Fintype (Port k T n) := batchFinite k T n
    inferInstanceAs (Fintype (Fin k × Port k T n))

/-- Row-major enumeration of the original batches after these packing stages. -/
local instance {n : ℕ} : Fintype (Port k Team n) := batchFinite k Team n

/-- Give each physical leaf its own fine private table, even when its public
layout and scalar field state coincide with those of another leaf. -/
def Inputs (leaf : A 0 → Network D P bits) (Team Param Gadget : Type)
    [Fintype Team] [Fintype Param] (exp : ℕ) :
    (n : ℕ) → Leaves k (A 0) n → Type
  | 0, a => Tracked Team Param Gadget exp (leaf a)
  | n+1, a => (i : Fin k) → Inputs leaf Team Param Gadget exp n (a i)

/-- Product of all conditioned original leaf tensors. -/
noncomputable def inputValue (leaf : A 0 → Network D P bits) (values : Gadget → E) :
    (n : ℕ) → (a : Leaves k (A 0) n) → Inputs leaf Team Param Gadget exp n a →
      Ports (width bits k n) → MvPolynomial Param E
  | 0, _, t, x => (t.valued values).tensor x
  | n+1, a, t, x => ∏ i, inputValue leaf values n (a i) (t i) (fun p => x (i,p))

variable (F : Adaptive.Program (B := B) e view) (save : ProgramStorage F) (pos : e.Entry → Gadget)

/-- Public state at the end of the given attained profile history. -/
noncomputable def state (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (q : (F.system.histories n hn a).Index) : A n :=
  (F.system.layer n).state ((F.system.histories n hn a).term q)

set_option maxHeartbeats 1500000 in
/-- The tagged tables on the actual stored layout at the end of that history. -/
noncomputable def replay :
    (n : ℕ) → (hn : n ≤ steps) → (a : Leaves k (A 0) n) →
      Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a →
      (q : (F.system.histories n hn a).Index) →
      Tracked (Port k Team n) Param Gadget exp (view n (state F n hn a q)).pack.layout
  | 0, _, _, t, _ => t
  | n+1, hn, a, t, q => by
    let hj : n < steps := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => state F n hj.le (a j) (q.1 j)
    let input := fun j : Fin k => replay n hj.le (a j) (t j) (q.1 j)
    exact (save i c q.2).tracked (Tracked.output e pos (F.step i c) input q.2)

set_option maxHeartbeats 1800000 in
/-- The original product is the sum over the very same attained public
histories. Private fine assignments on different leaves remain distinct. -/
theorem sum_replay (values : Gadget → E) (lookup : ∀ i, values (pos i) = e.entry i)
    (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (t : Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a)
    (x : Ports (width bits k n)) :
    inputValue (fun a => (view 0 a).pack.layout) values n a t x =
      ∑ q, ((replay F save pos n hn a t q).valued values).tensor x := by
  induction n with
  | zero =>
    exact (Fintype.sum_unique (fun _ : PUnit => (t.valued values).tensor x)).symm
  | succ n ih =>
    let hj : n < steps := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let H := fun j : Fin k => F.system.histories n hj.le (a j)
    let childState := fun j (q : (H j).Index) => state F n hj.le (a j) q
    let childTag := fun j (q : (H j).Index) => replay F save pos n hj.le (a j) (t j) q
    change (∏ j, inputValue _ values n (a j) (t j) (fun p => x (j,p))) = _
    trans ∏ j : Fin k, ∑ h : (H j).Index, ((childTag j h).valued values).tensor (fun p => x (j,p))
    · apply Finset.prod_congr rfl
      intro j _
      exact ih hj.le (a j) (t j) (fun p => x (j,p))
    rw [Fintype.prod_sum]
    change _ = ∑ y : Σ c : ∀ j, (H j).Index, (F.step i (fun j => childState j (c j))).Index e,
      ((replay F save pos (n+1) hn a t y).valued values).tensor x
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro c _
    let child := fun j : Fin k => childState j (c j)
    let tags := fun j : Fin k => childTag j (c j)
    refine (Tracked.sum_output e pos (F.step i child) tags values lookup x).trans ?_
    apply Finset.sum_congr _ (fun q _ => (Storage.tracked_tensor (save i child q)
      (Tracked.output e pos (F.step i child) tags q) values x).symm)
    exact congrArg (@Fintype.elems ((F.step i child).Index e)) (Subsingleton.elim _ _)

end Diagonal.CellEntries.Replay

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochRoundInitial

/-!
# The site potential and its initial segment realization

The nonlocal site width `B` counts each active wire once. The incidence
histogram counts both ends. The subdivision of the actual input pack turns the
site potential into the two initial bounds used in the shortening recurrence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Shortening BorderVNP.Epoch Finset
open scoped Classical

variable {D : ℕ} {P R I : Type*} [Fintype I] {bits : P → ℕ} {d : ℕ} {L h : ℝ}
  {p : Pack D P bits R} (s : SiteRoutes p I d L)

/-- Total nonlocal charged width of the site pack. -/
noncomputable def nonlocalWidth : ℝ := ∑ e, if s.active e then (p.layout.width e : ℝ) else 0

/-- Incidence concentration at the start and end sites of every active wire. -/
noncomputable def incidenceConcentration : ℝ := tileConcentration s.incidence

/-- The quantity `I = B + λ Xsite` of Lemma 6.1, evaluated on an actual pack. -/
noncomputable def potential (weight : ℝ) : ℝ := s.nonlocalWidth + weight * s.incidenceConcentration

/-- Nonlocal width and incidence concentration are both nonnegative. -/
theorem nonneg_width_concentration : 0 ≤ s.nonlocalWidth ∧ 0 ≤ s.incidenceConcentration := by
  refine ⟨sum_nonneg (fun _ _ => ?_),mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩
  split_ifs <;> positivity

/-- Initial length and concentration in the precise normalization expected by
`Shortening.exists_shortening_epoch`. Both estimates use the actual geodesic subdivision. -/
theorem initial_for_recurrence (hh : 0 < h) (hL : 0 ≤ L) {weight M : ℝ} (hweight : 0 < weight)
    (hM : s.potential weight ≤ M) :
    chargedLength (p.layout.subdivide (s.routes h)) (s.physical h) (fun j => s.active j.1) ≤ M*L ∧
    tileConcentration (s.midpointBits hh) ≤ M * (Fintype.card (Hop I L h) / weight) := by
  obtain ⟨hw,hx⟩ := s.nonneg_width_concentration
  change s.nonlocalWidth + weight * s.incidenceConcentration ≤ M at hM
  have h1 : s.nonlocalWidth ≤ M := by linarith [mul_nonneg hweight.le hx]
  have h2 : s.incidenceConcentration ≤ M / weight := (le_div_iff₀ hweight).mpr (by linarith)
  constructor
  · apply (s.chargedLength_subdivided hh).trans
    simpa only [nonlocalWidth,mul_comm L] using (mul_le_mul_of_nonneg_right h1 hL)
  have he : tileConcentration (s.midpointBits hh) ≤
      (Fintype.card (Hop I L h) : ℝ)*s.incidenceConcentration := s.initial_midpoint_concentration hh
  exact he.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans_eq (by ring))

/-- Subdivision preserves the exact tensor and bounds both modes of the physical record count
with one catalog-dependent constant. -/
theorem initial_tensor_records [Fintype P] [CommSemiring R] (prior payload : p.layout.Site → ℕ) :
    (s.subdivided h).tensor = p.tensor ∧
    ∀ (expanded : Bool) (M : ℕ), (∀ a : I → Deck (d+1), localRecords p.layout expanded prior payload
      (fun v => reduceMove d (s.origin v) = a) ≤ M) →
      ∀ b, 1 + localRecords (s.subdivided h).layout expanded
        (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0))
        (fun v => productAddress d (s.physical h v) = b) ≤
        (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L h)))*(1+M) := by
  refine ⟨s.tensor_subdivided h,?_⟩
  intro ex M hold b
  have hr := s.localRecords_subdivided_le (h := h) ex prior payload M hold b
  apply (Nat.add_le_add_left hr 1).trans
  rw [Nat.mul_add,Nat.mul_one]
  omega

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPreparedChildren

/-!
# Charging and reindexing the actual children of a combining step

Coincident charged cables contribute zero length and do not enter the
midpoint census. They remain in the child layout. The slight reindexing of
the congruence level puts the same child sites at the domain of the chosen
whole-pack motion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep
open scoped Classical

variable {I : Type} [Fintype I]

/-- Transport a product surface through an equality of integer level names. -/
def levelCast {d l : ℕ} (hd : d = l) (x : SurfaceHost I d) : SurfaceHost I l := hd ▸ x

/-- Such reindexing preserves all actual distances. -/
theorem levelCast_dist {d l : ℕ} (hd : d = l) (x y : SurfaceHost I d) :
    dist (levelCast hd x) (levelCast hd y) = dist x y := by cases hd; rfl

variable {D d n k m : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}

/-- Positive-length charged cables are the active wires for motion and direction bins. -/
noncomputable def PlacedPack.active (p : PlacedPack D P bits K I d) (e : p.pack.layout.Edge) : Bool :=
  p.charged e && decide (p.site (p.pack.layout.src e) ≠ p.site (p.pack.layout.dst e))

/-- An active cable is charged and has distinct endpoints. -/
theorem PlacedPack.active_iff (p : PlacedPack D P bits K I d) (e : p.pack.layout.Edge) :
    p.active e = true ↔ p.charged e = true ∧ p.site (p.pack.layout.src e) ≠ p.site (p.pack.layout.dst e) := by
  simp only [active,Bool.and_eq_true,decide_eq_true_eq]

namespace PreparedBins

variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))

/-- Sites of the child at the equal domain level of the whole-pack motion. -/
def childSites (i : Fin k) (v : (child i).pack.layout.Site) : SurfaceHost (Cube D) ((d+1)+2*n) :=
  levelCast (Nat.add_right_comm d (2*n) 1) ((child i).site v)

/-- Transporting the chosen labels does not change their type or their integral carry. -/
noncomputable def Labels.transport {a l : ℕ} {input : Fin k → Pack D P bits K}
    {active : ∀ i, (input i).layout.Edge → Bool} {sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) a}
    (L : Labels B input active sites) (hl : a = l) :
    Labels B input active (fun i v => levelCast hl (sites i v)) := by cases hl; exact L

/-- Every physically prepared child has actual integral lifts for its active cables. -/
theorem exists_childLabels
    (sitesMem : ∀ i v, Catalog.relative (d+2*n) ((child i).site v) ∈ S)
    (short : ∀ i e, (child i).charged e = true →
      dist ((child i).site ((child i).pack.layout.src e)) ((child i).site ((child i).pack.layout.dst e)) ≤ 2*h) :
    Nonempty (Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child)) := by
  obtain ⟨L⟩ := B.exists_labels (fun i => (child i).pack) (fun i => (child i).active) (fun i => (child i).site)
    sitesMem (fun w => ((child w.1).active_iff _ |>.mp w.2.property).2)
    (fun w => short w.1 w.2.val (((child w.1).active_iff _).mp w.2.property).1)
  exact ⟨L.transport _ (Nat.add_right_comm d (2*n) 1)⟩

variable [NeZero D]
variable (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
variable (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)

/-- The physical step built on the actual sorted sample tags. -/
noncomputable def placedStep
    (g : Placement (m := m) (parallelPacks fun i => (child i).pack)
      (jointBin (fun i => (child i).pack)
        (B.tag (d := d+1) (n := n) (fun i => (child i).pack) (fun i => (child i).active) L.kind L.lift) ω)
      (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart) (Cube D) (SurfaceHost (Cube D) (d+1))) :
    PlacedStep m B.Bin d child := ⟨_,_,fun _ => true,g⟩

/-- Physical placement preserves length cablewise, including coincident and
inactive retained cables. The tag determines the correct listed radius. -/
theorem keeps_length
    (g : Placement (m := m) (parallelPacks fun i => (child i).pack)
      (jointBin (fun i => (child i).pack)
        (B.tag (d := d+1) (n := n) (fun i => (child i).pack) (fun i => (child i).active) L.kind L.lift) ω)
      (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart) (Cube D) (SurfaceHost (Cube D) (d+1)))
    (hchart : g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart) :
    (B.placedStep child L ω g).KeepsLength := by
  intro i c
  let p := child i
  by_cases hc : p.active c = true
  · let w : Active (fun i => (child i).pack) (fun i => (child i).active) := ⟨i,c,hc⟩
    let a := sampleAddress (fun i => (child i).pack) (fun i => (child i).active) (fun w => speed (L.kind w).val)
      (fun w x => (⟨L.kind w,(B.chart (L.kind w)).code x⟩ : B.Bin))
      (fun w => sourceFrame (L.kind w).val (L.lift w)) (fun w => movedCarry (L.kind w).val (L.lift w))
      w (ω i)
    have hb : (B.placedStep child L ω g).bin ⟨i,c⟩ = some a := by
      change (if ht : p.active c then some _ else none) = _
      rw [dite_eq_left hc]
    simp only [hb, Option.isSome_some, ite_true]
    rw [ite_eq_left ((p.active_iff c).mp hc).1]
    have he := g.bin_length ⟨i,c⟩ a hb
    rw [hchart] at he
    have hold := L.length w
    rw [show dist (childSites child w.1 ((child w.1).pack.layout.src w.2.val))
        (childSites child w.1 ((child w.1).pack.layout.dst w.2.val)) = _ from levelCast_dist _ _ _] at hold
    exact he.trans hold.symm
  · have hb : (B.placedStep child L ω g).bin ⟨i,c⟩ = none := by
      change (if ht : p.active c then some _ else none) = _
      rw [dite_eq_right hc]
    simp only [hb, Option.isSome_none, Bool.false_eq_true, ite_false]
    by_cases hcharged : p.charged c = true
    · have he : p.site (p.pack.layout.src c) = p.site (p.pack.layout.dst c) := by
        by_contra hne; exact hc ((p.active_iff c).mpr ⟨hcharged,hne⟩)
      rw [ite_eq_left hcharged,he,dist_self]
    · rw [ite_eq_right hcharged]

end PreparedBins
end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochSampleVariance

/-!
# The variance radius of the actual sampled bin counts

Splitting a tile count by relative direction, length and speed can only
decrease the sum of its squares. The absolute tile part of every sampled
active wire address equals the tile of its physically moved midpoint.
Thus the single-pack radius required by (6.2) is bounded by its old
midpoint concentration times the fixed motion-fiber constant.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Cover Cover.Frame Epoch Framed Hecke Packing PackMotions SeedIntervals Finset
open scoped Classical BorderVNP.Epoch.Cube


variable {D : ℕ} {P : Type} {bits : P → ℕ}

private theorem refined_tile_energy {T B : Type} [Fintype T] [DecidableEq T] [Fintype B]
    (N : Network D P bits) (mask : N.Edge → Bool) (tag : N.Edge → Option (T × B))
    (loc : {x : N.Edge // mask x = true} → T) (hm : ∀ x, (tag x).isSome = mask x)
    (ht : ∀ x : {x : N.Edge // mask x = true}, ∀ a, tag x.val = some a → loc x = a.1) :
    binEnergy (fun a => (count N tag a : ℝ)) ≤ binEnergy (tileMass loc (fun x => (N.width x.val : ℝ))) := by
  classical
  let f (t : T) (b : B) := (count N tag (t,b) : ℝ)
  have row (t : T) : (∑ b, f t b) = tileMass loc (fun x => (N.width x.val : ℝ)) t := by
    simp only [f,count_eq_sum,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
    rw [sum_comm]
    let g (x : N.Edge) := ∑ b : B, if tag x = some (t,b) then (N.width x : ℝ) else 0
    change ∑ x, g x = _
    rw [← Fintype.sum_subtype_add_sum_subtype (fun x => mask x = true) g]
    have hz : (∑ x : {x : N.Edge // ¬mask x = true}, g x.val) = 0 := by
      apply sum_eq_zero
      intro x _
      have hn : tag x.val = none := by
        cases he : tag x.val with
        | none => rfl
        | some a => exact False.elim (x.property ((hm x.val).symm.trans (by simp [he])))
      simp [g,hn]
    rw [hz,add_zero]
    apply sum_congr rfl
    intro x _
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp ((hm x.val).trans x.property)
    rcases a with ⟨t',b'⟩
    by_cases h : t' = t <;> simp [g,ha,ht x _ ha,h]
  have hrow (t : T) : (∑ b, f t b ^ 2) ≤ (tileMass loc (fun x => (N.width x.val : ℝ)) t)^2 := by
    rw [← row,pow_two,sum_mul]
    apply sum_le_sum
    intro b _
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := f t) (fun _ _ => Nat.cast_nonneg _) (mem_univ b))
      (Nat.cast_nonneg _)
  unfold binEnergy
  rw [Fintype.sum_prod_type]
  exact sum_le_sum fun t _ => hrow t

variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) {copies d n : ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (kind : Active input active → B.types) (lift : Active input active → Cube D → gamma 1)

/-- The particular midpoint carried by a catalogued active wire, in its source
quotient. Translating the whole lifted geodesic by the wire's common tile lift
preserves its midpoint and both oriented endpoints. -/
noncomputable def labelMidpoint (w : Active input active) : SurfaceHost (Cube D) d :=
  productProjection _ (translatePoint (lift w) (kind w).val.center)

private theorem shift_line_zero {I : Type*} (x : HyperbolicHost I) (v : PiLp 2 (fun _ : I => ℂ)) :
    shiftTo x (productLine v 0) = x := by
  refine (congrArg (shiftTo x) ?_).trans (shiftTo_chart_zero x)
  ext1 i
  change tangentLine (unitDirection (v i)) (0 * ‖v i‖) = tangentChart 0
  simp [tangentLine]

/-- The absolute component of the actual finite sample bin is exactly the
tile name of the moved midpoint, including for a center on a seam. -/
theorem sample_midpoint_tile (w : Active input active)
    (s : PackSample (lattice 1) elliptic (Cube D) (d+2) n) :
    productTileName (d+1) (sampleMove s (labelMidpoint (d := d+2+2*n) B input active kind lift w)) =
      shiftedAddress s.2.2 (movedCarry (kind w).val (lift w) s.1 s.2.1) := by
  let t := shiftedAddress s.2.2 (movedCarry (kind w).val (lift w) s.1 s.2.1)
  let conf := configuration (kind w).val (lift w) s.1 s.2.1
  have H := projects_line (kind w).val (lift w) s 0
  change sampleMove s (productProjection _ (translatePoint (lift w)
    (shiftTo (kind w).val.center (productLine (kind w).val.direction 0)))) =
    tileProject t (shiftTo conf.1 (productLine conf.2 0)) at H
  rw [shift_line_zero,shift_line_zero] at H
  exact (congrArg (productTileName (d+1)) H).trans
    (tileProject_address t conf.1 (configuration_center (kind w).val (lift w) s.1 s.2.1))

set_option maxHeartbeats 1200000 in
/-- Relative-bin counts refine the physical moved midpoint tile counts. -/
theorem tag_refines_midpoints (i : Fin copies) (s : PackSample (lattice 1) elliptic (Cube D) (d+2) n) :
    binEnergy (fun a => (count (input i).layout (B.tag (d := d+2) (n := n) input active kind lift i s) a : ℝ)) ≤
    binEnergy (tileMass (fun x : {x : (input i).layout.Edge // active i x = true} =>
      productTileName (d+1) (sampleMove s (labelMidpoint (d := d+2+2*n) B input active kind lift ⟨i,x⟩)))
      (fun x => ((input i).layout.width x.val : ℝ))) := by
  classical
  let E := {x : (input i).layout.Edge // active i x = true}
  let mid (x : E) := labelMidpoint (d := d+2+2*n) B input active kind lift ⟨i,x⟩
  let loc (x : E) := productTileName (d+1) (sampleMove s (mid x))
  let w (x : E) := ((input i).layout.width x.val : ℝ)
  let tag := B.tag (d := d+2) (n := n) input active kind lift i s
  have hm (x) : (tag x).isSome = active i x := by
    by_cases hx : active i x = true
    · simp [tag,PreparedBins.tag,sampledBin,hx]
    · simp [tag,PreparedBins.tag,sampledBin,Bool.eq_false_iff.mpr hx]
  have ht (x : E) (a) (ha : tag x.val = some a) : loc x = a.1 := by
    have hs := sample_midpoint_tile (d := d) (n := n) B input active kind lift ⟨i,x⟩ s
    have he := Option.some.inj (by simpa [tag,PreparedBins.tag,sampledBin,x.property] using ha)
    exact hs.trans (congrArg Prod.fst he)
  exact refined_tile_energy (input i).layout (active i) tag loc hm ht

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPreparedPlacement

/-!
# Mean coverage of the actual physically fitted parallel pack

The preparation controls every sufficiently deep cover and every whole-pack
sample. Physical slots are classified with exactly the same bins whose
finite-sample means enter the first quantitative shortening estimate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Set Filter
open scoped Classical Topology BorderVNP.Epoch.Cube

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) {copies d n : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
variable (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) d)

variable [NeZero D]

set_option maxHeartbeats 900000 in
/-- A word cutoff is chosen for the prepared catalog and a depth cutoff for the short
scale. For every finite input at these levels, the exact sampled-bin partition gives
a fitted physical placement and half coverage by the true mean, simultaneously for
all whole-pack samples. -/
theorem eventually_fitted {ν : ℝ} (hh : 0 ≤ h) (hη : η ≤ ν/4) :
    ∀ᶠ n in atTop, ∃ l, ∀ d ≥ l, ∀ {copies m : ℕ} {P : Type} {bits : P → ℕ}
      (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
      (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) ((d+1)+2*n))
      (L : Labels B input active sites) (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (d+1) n),
      let mb := B.tag (d := d+1) (n := n) input active L.kind L.lift
      let bin := jointBin input mb ω
      let perm := CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart (T := Cube D → Deck (d+1))
      ∃ g : Placement (m := m) (parallelPacks input) bin perm (Cube D) (SurfaceHost (Cube D) (d+1)),
        g.old = movedOld input ω sites ∧
        g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart ∧
        g.project = (fun a => tileProject a.1) ∧
        g.fits (parallelPacks input) bin perm (fun _ => true) h ν ∧
        (g.input (parallelPacks input) bin perm / copies) / 2 ≤ matchedLength perm (fun a => 2*(g.chart a).radius)
          (binMean input mb (sampleProb (d+1) n)) := by
  have mix := eventually_catalog_half (D := D) (I := Cube D) (fun t : B.types => speed t.val)
    B.length (fun t => (B.chart t).code) (fun t => (B.chart t).perm) (fun t b => (B.regular t b).1)
    (fun t b => (B.regular t b).2) B.invariant (fun t => mul_nonneg (by norm_num) t.val.positive.le)
  obtain ⟨l,hl⟩ := eventually_length (I := Cube D) (2*h) (by linarith)
  obtain ⟨lR,hR⟩ := parallel_realizes (D := D) (K := K) (S := B.types) (2*h) (by linarith)
  filter_upwards [mix] with n hn
  refine ⟨max l lR,?_⟩
  intro d hd copies m P bits input active sites L ω mb bin perm
  let r := fun t : B.types => t.val.radius
  let shape := fun w : Active input active => (L.kind w).val
  let data := parallelData input active L.kind shape L.lift ω
  let old := movedOld input ω sites
  let p := parallelPacks input
  have hs (w : Active input active) : productProjection _ (translatePoint (L.lift w) (shape w).ends.1) =
      sites w.1 ((input w.1).layout.src w.2.val) := by
    exact L.src w
  have ht (w : Active input active) : productProjection _ (translatePoint (L.lift w) (shape w).ends.2) =
      sites w.1 ((input w.1).layout.dst w.2.val) := by
    exact L.dst w
  have short (w : Active input active) : 2*(shape w).radius ≤ 2*h :=
    mul_le_mul_of_nonneg_left (B.short _ (L.kind w).property) (by norm_num)
  have lens (w : Active input active) (s : PackSample (lattice 1) elliptic (Cube D) (d+1) n) :
      dist (sampleMove s (sites w.1 ((input w.1).layout.src w.2.val)))
        (sampleMove s (sites w.1 ((input w.1).layout.dst w.2.val))) = B.length (L.kind w) := by
    rw [←hs w,←ht w]
    exact hl (d+1) (by omega) n _ _ _ (short w)
  have re := hR (d+1) (by omega) n copies input active L.kind shape L.lift ω r sites (fun _ => rfl) short hs ht
  have hbin : CanonicalPlacement.bin r B.chart p data = bin :=
    parallel_bin input active L.kind shape L.lift ω r B.chart
  have fitted := CanonicalPlacement.exists_placement (m := m) r B.chart p data old tileProject
    tileProject_nonexpanding re (fun t => ⟨t.val.positive.le,B.short _ t.property⟩) hη
  rw [hbin] at fitted
  obtain ⟨g,hg,hc,hp,hfit⟩ := fitted
  refine ⟨g,hg,hc,hp,hfit,?_⟩
  have he := hn input active L.kind (d+1) (fun w => sourceFrame (shape w) (L.lift w))
    (fun w => movedCarry (shape w) (L.lift w)) (fun i s v => sampleMove s (sites i v)) ω lens
  let mean := binMean input mb (sampleProb (d+1) n)
  let leng : (Cube D → Deck (d+1)) × B.Bin → ℝ := catalogLength B.length (d+1)
  change chargedLength p.layout old (fun c => (bin c).isSome) / copies / 2 ≤ matchedLength perm leng mean at he
  have leftEq : g.input p bin perm = chargedLength p.layout old (fun c => (bin c).isSome) :=
    congrArg (fun place => chargedLength p.layout place (fun c => (bin c).isSome)) hg
  have rightEq : (fun a => 2*(g.chart a).radius) = leng :=
    congrArg (fun chart : (Cube D → Deck (d+1)) × B.Bin → SeedChart (Cube D) D =>
      fun a => 2*(chart a).radius) hc
  exact (congrArg (fun x : ℝ => x / copies / 2) leftEq).le.trans
    (he.trans_eq (congrArg (fun f => matchedLength perm f mean) rightEq.symm))

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPreparedMean

/-!
# The norm of the sampled bin mean for prepared segment types

Uniform post-translation divides the total active width equally among tiles.
The shortest prepared length then bounds this width by the normalized
charged length. The resulting multiplier is fixed before the cover level,
the fan-in and the sampled motions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions Set Filter
open scoped Classical Topology BorderVNP.Epoch.Cube

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) {copies d n : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
variable (kind : Active input active → B.types) (b : Active input active → Cube D → gamma 1)

/-- Each tagged relative classifier fiber is either a regular bin of its type
or the empty set when the two public type indices differ. -/
theorem measurable_catalogCode (t : B.types) (u : B.Bin) :
    MeasurableSet ((fun x => (⟨t,(B.chart t).code x⟩ : B.Bin)) ⁻¹' {u}) := by
  rcases u with ⟨u,b⟩
  by_cases he : t = u
  · subst u
    simpa only [Set.preimage,mem_singleton_iff,Sigma.mk.inj_iff,heq_eq_eq,true_and] using (B.regular t b).1
  · have hf : (fun x => (⟨t,(B.chart t).code x⟩ : B.Bin)) ⁻¹' {⟨u,b⟩} = ∅ := by
      ext x
      simp [Sigma.ext_iff,he]
    rw [hf]; exact MeasurableSet.empty

set_option maxHeartbeats 600000 in
/-- The true mean norm bound for the chosen whole-pack sample, directly in terms
of the charged length of the actual measured union of input sites. -/
theorem tag_mean_norm {δ : ℝ} (hδ : 0 < δ) (hmin : ∀ t : B.types, δ ≤ B.length t)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) d n)
    (hl : ∀ w : Active input active, ∀ s : PackSample (lattice 1) elliptic (Cube D) d n,
      dist (sampleMove s (sites w.1 ((input w.1).layout.src w.2.val)))
        (sampleMove s (sites w.1 ((input w.1).layout.dst w.2.val))) = B.length (kind w)) :
    let mb := B.tag (d := d) (n := n) input active kind b
    Real.sqrt (Fintype.card (Cube D → Deck d)) * Real.sqrt (binEnergy (binMean input mb (sampleProb d n))) ≤
      δ⁻¹ * (chargedLength (parallelPacks input).layout (movedOld input ω sites)
        (fun c => (jointBin input mb ω c).isSome) / copies) := by
  intro mb
  have H := sampledBinMean_norm_le_chargedLength (I := Cube D) (B := B.Bin) (depth := d) (n := n) (Q := SurfaceHost (Cube D) d) input active (fun w => speed (kind w).val)
    (fun w x => (⟨kind w,(B.chart (kind w)).code x⟩ : B.Bin))
    (fun w => sourceFrame (kind w).val (b w)) (fun w => movedCarry (kind w).val (b w))
    (fun w => B.measurable_catalogCode (kind w))
    (fun i s v => sampleMove s (sites i v)) ω (fun w => B.length (kind w)) hδ (fun w => hmin (kind w)) hl
  dsimp only [mb,tag,movedOld]
  rw [inv_mul_eq_div]
  exact H

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPreparedMidpoints

/-!
# Midpoint addresses for the actual prepared placements

The midpoint of a classified cable is the projection of its sampled chart
center in its own tile. The fitted placement preserves its endpoint distance,
so projection gives the required bound by half its true length. The same
tie-resolved tile test identifies the centers of the replacement seeds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Set
open scoped Classical

variable {D : ℕ} [NeZero D] {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) {copies d n m : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) ((d+1)+2*n))
    (L : Labels B input active sites)
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (d+1) n)

omit [NeZero D] in
private theorem dist_center_src {c : HyperbolicHost (Cube D)} {v : Direction D ℂ} {r : ℝ}
    (hv : ‖v‖ = 1) (hr : 0 ≤ r) : dist c (endpoint c v r true) = r := by
  have hz : productLine (-v) 0 = productChart 0 := by
    ext1 i
    change tangentLine _ (0 * _) = tangentChart 0
    simp [tangentLine]
  calc
    _ = dist (shiftTo c (productLine (-v) 0)) (shiftTo c (productLine (-v) r)) := by
      rw [hz,shiftTo_chart_zero]; rfl
    _ = r := by rw [(shiftTo_isometry c).dist_eq,dist_productLine,zero_sub,abs_neg,abs_of_nonneg hr,norm_neg,hv,mul_one]

/-- The midpoint and address hypotheses of the two physical epoch bounds hold for
every sampled placement, with the same midpoint for its record and concentration counts. -/
theorem physical_midpoints :
    let mb := B.tag (d := d+1) (n := n) input active L.kind L.lift
    let bin := jointBin input mb ω
    let p := parallelPacks input
    let perm := CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart (T := Cube D → Deck (d+1))
    ∀ (g : Placement (m := m) p bin perm (Cube D) (SurfaceHost (Cube D) (d+1))),
      g.old = movedOld input ω sites →
      g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart →
      g.project = (fun a => tileProject a.1) →
      ∃ (oldMid : p.layout.Edge → SurfaceHost (Cube D) (d+1))
        (addr : p.layout.Edge → (Cube D → Deck (d+1)) × B.Bin),
        (∀ c a, bin c = some a → addr c = a ∧ a.1 = productTileName d (oldMid c) ∧
          dist (oldMid c) (g.old (p.layout.src c)) ≤ dist (g.old (p.layout.src c)) (g.old (p.layout.dst c))/2) ∧
        ∀ a, (perm 0 a).1 = productTileName d (g.project a (g.chart a).center) := by
  intro mb bin p perm g hold hchart hproject
  let shape := fun w : Active input active => (L.kind w).val
  let data := parallelData input active L.kind shape L.lift ω
  let r := fun t : B.types => t.val.radius
  have hbins : CanonicalPlacement.bin r B.chart p data = bin :=
    parallel_bin input active L.kind shape L.lift ω r B.chart
  let mid := fun c : p.layout.Edge => match data c with
    | some y => tileProject y.tile y.center
    | none => surfaceMidpoint (g.old (p.layout.src c)) (g.old (p.layout.dst c))
  let reserve : B.types := ⟨B.nonempty.choose,B.nonempty.choose_spec⟩
  let fallback : B.Bin := ⟨reserve,(B.chart reserve).code (reserve.val.center,reserve.val.direction)⟩
  let addr := fun c : p.layout.Edge => (bin c).getD (productTileName d (mid c),fallback)
  refine ⟨mid,addr,?_,?_⟩
  · intro c a ha
    refine ⟨by simp [addr,ha],?_⟩
    have he := congrFun hbins c
    rw [ha] at he
    change (data c).map (CanonicalPlacement.address r B.chart) = some a at he
    cases hd : data c with
    | none => simp [hd] at he
    | some y =>
      have hy : CanonicalPlacement.address r B.chart y = a := Option.some.inj (by simpa [hd] using he)
      subst a
      have hm : mid c = tileProject y.tile y.center := by simp [mid,hd]
      rw [hm]
      refine ⟨(tileProject_address y.tile y.center y.mem).symm,?_⟩
      have hs : tileProject y.tile (endpoint y.center y.direction (r y.kind) true) = g.old (p.layout.src c) := by
        by_cases hc : active c.1 c.2
        · let w : Active input active := ⟨c.1,c.2,hc⟩
          have hey : record (shape w) (L.kind w) (L.lift w) (ω c.1) = y :=
            Option.some.inj (by simpa [data,parallelData,hc,w] using hd)
          subst y
          rw [hold]
          have hproj := projects (shape w) (L.kind w) (L.lift w) (ω c.1) true
          simp only [ite_true] at hproj
          rw [L.src w] at hproj
          exact hproj
        · simp [data,parallelData,hc] at hd
      rw [g.bin_length _ _ ha,hchart,← hs]
      calc
        _ ≤ dist y.center (endpoint y.center y.direction (r y.kind) true) := tileProject_nonexpanding _ _ _
        _ = r y.kind := dist_center_src y.norm y.kind.val.positive.le
        _ = _ := by change r y.kind = 2*r y.kind/2; ring
  · intro a
    rw [hproject,hchart]
    exact (tileProject_address a.1 _ (B.relative a.2.1 a.2.2)).symm

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTaggedHistoryDense

/-! # Saving an adaptive physical step in stable public row order

The directory stores only live cable rows, ordered by their public
addresses. A row permutation carries its charge and midpoint with it.
The tensor, total charged length and the full vector of tile populations
are consequently preserved before preparing the next round.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PlacedPack

open Crossing Cover Epoch Packing CombiningStep
open scoped BigOperators Classical

variable {D d r : ℕ} {P I : Type} [Fintype I] {bits : P → ℕ} {K : Type*}
    (p : PlacedPack D P bits K I d) (number : p.pack.layout.Edge ↪ Fin r)

/-- Save the placed pack in the same live row order used by the public
directory, retaining the host site, charge and midpoint of each real cable. -/
noncomputable def dense : PlacedPack D P bits K I d where
  pack := DirectoryCircuit.densePack p.pack number
  site := p.site
  charged := p.charged ∘ (Names.denseSlot p.pack.layout number).symm
  midpoint := p.midpoint ∘ (Names.denseSlot p.pack.layout number).symm

/-- Every external tensor entry survives the actual dense save. -/
theorem dense_tensor [CommSemiring K] (x : Ports bits) :
    (p.dense number).pack.tensor x = p.pack.tensor x :=
  Names.value_denseLayout p.pack.layout number p.pack.table x

/-- Original endpoint coordinates at the stable live row. -/
theorem dense_endpoints (c : p.pack.layout.Edge) :
    (p.dense number).pack.layout.src (Names.denseSlot p.pack.layout number c) = p.pack.layout.src c ∧
    (p.dense number).pack.layout.dst (Names.denseSlot p.pack.layout number c) = p.pack.layout.dst c :=
  ⟨Names.src_slot p.pack.layout _ _ c, Names.dst_slot p.pack.layout _ _ c⟩

/-- The dense row keeps the original integral bit width. -/
theorem dense_width (c : p.pack.layout.Edge) :
    (p.dense number).pack.layout.width (Names.denseSlot p.pack.layout number c) = p.pack.layout.width c :=
  Names.width_slot p.pack.layout _ _ c

/-- The physical charge and chosen midpoint are carried at the saved row. -/
theorem dense_marks (c : p.pack.layout.Edge) :
    (p.dense number).charged (Names.denseSlot p.pack.layout number c) = p.charged c ∧
    (p.dense number).midpoint (Names.denseSlot p.pack.layout number c) = p.midpoint c := by
  exact ⟨congrArg p.charged ((Names.denseSlot p.pack.layout number).symm_apply_apply c),
    congrArg p.midpoint ((Names.denseSlot p.pack.layout number).symm_apply_apply c)⟩

/-- The charged length on the quotient host is preserved cable by cable. -/
theorem dense_length : (p.dense number).length = p.length := by
  unfold length chargedLength
  refine (Fintype.sum_equiv (Names.denseSlot p.pack.layout number) _ _ fun c => ?_).symm
  rw [(p.dense_marks number c).1, p.dense_width number c,
    (p.dense_endpoints number c).1, (p.dense_endpoints number c).2]
  rfl

/-- The positive-length and charged test with the actual chosen midpoint
selects exactly the old cable at each tile. -/
theorem dense_occupies (t : I → Deck (d+1)) (c : p.pack.layout.Edge) :
    (p.dense number).occupies t (Names.denseSlot p.pack.layout number c) ↔ p.occupies t c := by
  unfold occupies
  rw [(p.dense_marks number c).1, (p.dense_endpoints number c).1,
    (p.dense_endpoints number c).2, (p.dense_marks number c).2]
  rfl

/-- Each tile retains its exact integral population of positive-length
charged widths, including all boundary midpoint choices. -/
theorem dense_population (t : I → Deck (d+1)) :
    testedWidth (p.dense number).pack.layout.width ((p.dense number).occupies t) =
      testedWidth p.pack.layout.width (p.occupies t) := by
  unfold testedWidth
  refine (Fintype.sum_equiv (Names.denseSlot p.pack.layout number) _ _ fun c => ?_).symm
  rw [p.dense_occupies number t c, p.dense_width number c]

/-- The physical concentration read by the next round is identical. -/
theorem dense_concentration : (p.dense number).concentration = p.concentration := by
  unfold concentration
  simp_rw [p.dense_population number]

end Shortening.PlacedPack

namespace Shortening.Adaptive.Program

open Crossing

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    (e : PaidIdentity K D m)
    (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (step : ∀ (i : Fin b) (c : Fin k → Prepared good i.val),
      PlacedStep m (B i) (depth (i.val+1)) (fun j => (c j).val))
    (size : ∀ (i : Fin b) (c : Fin k → Prepared good i.val), (step i c).Index e → ℕ)
    (number : ∀ (i : Fin b) (c : Fin k → Prepared good i.val) (q : (step i c).Index e),
      ((step i c).result e q).pack.layout.Edge ↪ Fin (size i c q))
    (closed : ∀ (i : Fin b) (c : Fin k → Prepared good i.val) (q : (step i c).Index e),
      good (i.val+1) (((step i c).result e q).dense (number i c q)))

/-- The actual successor is the densely saved output, using the live row
numbers derived at this histogram. Geometric closure only specifies the
admissible prepared states for the following step. -/
noncomputable def ofDenseClosed : Program (B := B) e (fun n (p : Prepared good n) => p.val) where
  step := step
  advance i c q := ⟨((step i c).result e q).dense (number i c q), closed i c q⟩
  tensor i c q x := ((step i c).result e q).dense_tensor (number i c q) x
  length i c q := ((step i c).result e q).dense_length (number i c q)
  concentration i c q := ((step i c).result e q).dense_concentration (number i c q)

/-- The saved successor of this concrete program supplies its tagged
history adapter at every node and histogram. -/
noncomputable def denseClosedStorage :
    Diagonal.CellEntries.ProgramStorage (ofDenseClosed e good step size number closed) :=
  fun i c q => Diagonal.CellEntries.Storage.dense ((step i c).result e q).pack.layout (number i c q)

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckPackRunBounds

/-! # Capacity and mean invariants for all stages of the pack circuit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate
open VPVNP.VerifierNetwork (Frame)

variable {B : Type*} [Fintype B] {q l m w K P H : ℕ}

/-- One working width covers the entire sequence of K packs when all individual
candidate cells are bounded by H. -/
def packRunWidth (n P K H : ℕ) : ℕ :=
  choiceBits n (P*n) (K*H+H) ((P*n)*(K*H)+P*(n*(K*H+H)))

/-- The physically read and written bank-state specification of the compiled
stage. -/
def VerifiedPackStep (P : ℕ) (prob : Fin m → ℚ)
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w)) : Prop :=
  ∀ x base N A, PackInputFits q l m w P N A x base → ∃ j h, BankState P prob x base (step.eval x) j h

private theorem fitsAt (prob : Fin m → ℚ) (hn : ∀ j, 0 ≤ prob j) (hs : ∑ j, prob j = 1)
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (hc : ∀ i j b g, tableCount z i j b g ≤ H)
    (hw : packRunWidth (Fintype.card (Fin q → Deck l)) P K H ≤ w) (i : Fin K)
    (hc0 : ∀ b g, bankAt step z i.val b g ≤ i.val*H)
    (hT : ∀ b, ((P*Fintype.card (Fin q → Deck l) : ℕ) : ℚ)*baseAt prob z i.val b = storedAt step z i.val b) :
    PackInputFits q l m w P (K*H+H) ((P*Fintype.card (Fin q → Deck l))*(K*H))
      (stageAssignment z (priorAt step z i.val) i) (baseAt prob z i.val) := by
  let D := P*Fintype.card (Fin q → Deck l)
  refine ⟨hT,?_,?_,hw⟩
  · intro b
    change storedAt step z i.val b ≤ D*(K*H)
    have h₁ := baseAt_le prob hn hs z H hc i.val b
    have h₂ : (i.val : ℚ)*H ≤ (K : ℚ)*H :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) (Nat.cast_nonneg _)
    have hh : (storedAt step z i.val b : ℚ) ≤ (D : ℚ)*((K:ℚ)*H) := by
      rw [← hT b]
      exact mul_le_mul_of_nonneg_left (h₁.trans h₂) (Nat.cast_nonneg D)
    exact_mod_cast hh
  · rintro (_|j) b g
    · exact (hc0 b g).trans ((Nat.mul_le_mul_right H i.isLt.le).trans (Nat.le_add_right _ _))
    · exact (hc i j b g).trans (Nat.le_add_left _ _)

/-- The two stored banks stay within range and contain the exact physical
counts and cleared expected means at every prefix. -/
theorem runBankBounds (prob : Fin m → ℚ) (hn : ∀ j, 0 ≤ prob j) (hs : ∑ j, prob j = 1)
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (verified : VerifiedPackStep P prob step) (z : PackTables B q l m w K → Bool)
    (hc : ∀ i j b g, tableCount z i j b g ≤ H)
    (hw : packRunWidth (Fintype.card (Fin q → Deck l)) P K H ≤ w) (r : ℕ) (hr : r ≤ K) :
    (∀ b g, bankAt step z r b g ≤ r*H) ∧
    ∀ b, ((P*Fintype.card (Fin q → Deck l) : ℕ) : ℚ)*baseAt prob z r b = storedAt step z r b := by
  induction r with
  | zero => simp [baseAt]
  | succ r ih =>
    let i : Fin K := ⟨r,by omega⟩
    obtain ⟨hcounts,hT⟩ := ih (by omega)
    obtain ⟨j,h,hstate⟩ := verified _ _ _ _ (fitsAt prob hn hs step z hc hw i hcounts hT)
    obtain ⟨nextCount,nextMean⟩ := nextBank_eq step z i
    constructor
    · intro b g
      have h₁ : bankAt step z (r+1) b g = bankAt step z r b g + tableCount z i j b (h*g) :=
        (nextCount b g).trans (hstate.accumulated b g)
      rw [h₁,Nat.succ_mul]
      exact Nat.add_le_add (hcounts b g) (hc i j b (h*g))
    · intro b
      change ((P*Fintype.card (Fin q → Deck l) : ℕ) : ℚ)*baseAt prob z (i.val+1) b = storedAt step z (i.val+1) b
      rw [baseAt_succ,nextMean]
      exact hstate.selected.updated b

/-- Each circuit stage has a genuine selected finite candidate and deck
translation, with no assumption about a future pack's choice. -/
theorem allStates (prob : Fin m → ℚ) (hn : ∀ j, 0 ≤ prob j) (hs : ∑ j, prob j = 1)
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (verified : VerifiedPackStep P prob step) (z : PackTables B q l m w K → Bool)
    (hc : ∀ i j b g, tableCount z i j b g ≤ H)
    (hw : packRunWidth (Fintype.card (Fin q → Deck l)) P K H ≤ w) (i : Fin K) :
    ∃ j h, BankState P prob (stageAssignment z (priorAt step z i.val) i) (baseAt prob z i.val)
      (stateAt step z i) j h := by
  obtain ⟨hcounts,hT⟩ := runBankBounds prob hn hs step verified z hc hw i.val i.isLt.le
  exact verified _ _ _ _ (fitsAt prob hn hs step z hc hw i hcounts hT)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end
