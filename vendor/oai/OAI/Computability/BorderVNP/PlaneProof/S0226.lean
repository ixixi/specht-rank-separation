module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0204
public import OAI.Computability.BorderVNP.PlaneProof.S0215
public import OAI.Computability.BorderVNP.PlaneProof.S0211
public import OAI.Computability.BorderVNP.PlaneProof.S0080
public import OAI.Computability.BorderVNP.PlaneProof.S0218
public import OAI.Computability.BorderVNP.PlaneProof.S0161
public import OAI.Computability.BorderVNP.PlaneProof.S0170
public import OAI.Computability.BorderVNP.PlaneProof.S0019
public import OAI.Computability.BorderVNP.PlaneProof.S0162
public import OAI.Computability.BorderVNP.PlaneProof.S0178
public import OAI.Computability.BorderVNP.PlaneProof.S0219
public import OAI.Computability.BorderVNP.PlaneProof.S0195
public import OAI.Computability.BorderVNP.PlaneProof.S0187

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteWideBootScale

/-! # Uniform cost and literal space for the finite-field boot

All 81 extended-frame fields are stored after the physical startup prefix
and before the geometry stripe. The team-size exponent precedes the fixed
program and constant word-growth bound. The same estimates cover the full
interval from one processor to the stretched-exponential batch bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteBoot

open GeometryAdvice RoutingISA TeamContraction VPVNP Filter

/-- Start of the independent bootstrap advice after the program, ordinary
public arguments, handoff fields, and the older one-bit advice slot. -/
def offset (p : UniversalMachine.Program) (args regs r W n : ℕ) :=
  entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1)

/-- The actual proven native boot bound at the 81-word finite-field frame. -/
def bootTicks (W : ℕ) := setup.slots + (81*W)*(copyStripeBit.slots+1)+1 +
  (ExtendedFrame.setup.slots+8*81*(W+1)+8)

private theorem ticks_bound (W : ℕ) (hW : 0 < W) : bootTicks W ≤ 4096*W := by
  have h₁ : setup.slots ≤ 100 := by decide
  have h₂ : ExtendedFrame.setup.slots ≤ 100 := by decide
  have h₃ : copyStripeBit.slots+1 = 10 := by decide
  unfold bootTicks
  rw [h₃]
  omega

/-- For every sufficiently large length, every positive batch up to the
chosen upper bound fits both the real processor prefix and the entire
multi-bit boot stripe in the first quarter of the literal. -/
theorem eventually_fits (E : ℕ) {α : ℝ} (hα : (95/100:ℝ) < 1-α/3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ B : ℝ, 0 ≤ B → ∀ (p : UniversalMachine.Program) (args regs : ℕ),
      ∀ᶠ n : ℕ in atTop, ∀ r W : ℕ, 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ W →
      (W:ℝ) ≤ B*(TeamScales.logWidth r n:ℝ)^E →
      bootTicks W ≤ r*TeamScales.width n (95/100:ℝ) ∧
      offset p args regs r W n + width (81*W) r < TeamScales.literal α n/4 := by
  obtain ⟨ω,hω,all⟩ := GeometryAdviceRate.eventually_fits 0 E hα
  refine ⟨ω,hω,fun B hB p args regs => ?_⟩
  filter_upwards [all 4096 B (by norm_num) hB p (args+81) regs,eventually_ge_atTop 1] with n hn npos
  intro r W hr hbatch hW hword
  have hnreal : (1:ℝ) ≤ n := by exact_mod_cast npos
  have hrreal : (1:ℝ) ≤ r := by exact_mod_cast hr
  have cost : ((0+4096+0*1:ℕ):ℝ) ≤ 4096*r*(n:ℝ)^(93/100:ℝ)*(TeamScales.logWidth r n:ℝ)^0 := by
    simp only [pow_zero,mul_one]
    norm_num
    have one := Real.one_le_rpow hnreal (by norm_num : (0:ℝ) ≤ 93/100)
    nlinarith [mul_le_mul hrreal one (by norm_num : (0:ℝ) ≤ 1) (by positivity : (0:ℝ) ≤ r)]
  have h := hn r 0 0 4096 0 1 W hr hbatch le_rfl (by simp) cost hword
  have charge := h.1
  have room := h.2.1
  have packet : GeometryAdviceRate.packetWords 0 4096 0 1 ≥ 4096 := by decide
  have tw := ticks_bound W hW
  have bits := Nat.mul_le_mul_right W packet
  have stripe : width (81*W) r ≤ 81*W := width_le (by omega) hr (Nat.le_mul_of_pos_left _ hr)
  have hoff : offset p args regs r W n + 81*W =
      entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r (args+81) regs W n+1) := by
    unfold offset entryLiteral ProcessorSlots.prefixCapacity
    ring
  exact ⟨tw.trans (bits.trans ((Nat.le_add_left ..).trans charge)),(Nat.add_le_add_left stripe _).trans_lt (hoff ▸ room)⟩

end FiniteBoot

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBooleanGrid

/-! # Conditioned public placement of a physical weighted Boolean verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Diagonal.CellEntries Shortening ParseBatch VPVNP.BooleanTranscript
open scoped BigOperators Classical

private theorem filters_equal {α : Type*} (f g : Fintype α) {p q : α → Prop}
    (i : DecidablePred p) (j : DecidablePred q) (he : ∀ a, p a ↔ q a) :
    (@Finset.filter α p i (@Finset.univ α f)).card = (@Finset.filter α q j (@Finset.univ α g)).card := by
  congr 1
  ext a
  simp [he]

/-- Place the *already rewired* verifier, routing its private edges inside
the grid and keeping exactly its public leaf numbering at the boundary. -/
theorem tagged_verifier_bundle {D n s b : ℕ} {X W Param Gadget G J : Type}
    [Fintype X] [Fintype W] [Fintype Param] [Group G] [Fintype G] [Fintype J]
    (c : Circuit (X ⊕ W) s) (weighted : Param × Fin b → W)
    (volume h copies : ℕ) (size : (BooleanLayout.layout c weighted).network.bitVolume ≤ volume)
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (step : J → G)
    (invStep : ∀ j, ∃ k, step k = (step j)⁻¹) (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u)
    (input : X ≃ Fin n) (order : Fin (Fintype.card G) ≃ G) (slots : ℕ) (fit : n ≤ slots) :
    let M := (publicGridSlots position step input order (fun _ => 1) slots fit volume h).repeatGrid copies
    ∃ (Hidden : Type) (_ : Fintype Hidden) (term : Hidden → M.Tables (Entry Param Gadget)),
      (∀ z, Nonempty (PowerWords (Fin copies × Unit) Param Gadget b M (term z))) ∧
      ∀ (E : Type*) [CommRing E] (values : Gadget → E) (x : Fin copies → X → Bool),
        (∑ z, M.value (fun v a y => interpret values (term z v a y)) (fun p _ => x p.1 p.2)) =
        ∏ i, MvPolynomial.map (Int.castRingHom E) ((BooleanLayout.layout c weighted).network.value
          ((BooleanLayout.layout c weighted).tables (BooleanLayout.factor c BooleanLayout.powerWeight)) (fun p _ => x i p)) := by
  let L := BooleanLayout.layout c weighted
  let N := L.network.inDimension D
  let tags : N.Tables (Entry Param Gadget) := BooleanLayout.powerTags c weighted
  let sites : PowerSites Unit Param Gadget b N tags :=
    ⟨(BooleanLayout.powerSites c weighted).site, (BooleanLayout.powerSites c weighted).named,
      (BooleanLayout.powerSites c weighted).other⟩
  have size' : Fintype.card N.Site ≤ volume :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans size)
  obtain ⟨route⟩ := routed_public_slots step input order N L.distinct_input_leaves slots fit invStep size'
    (fun v => by
      apply le_trans _ (BooleanLayout.degree_bound c weighted v)
      have hu := L.internal_degree v
      exact le_trans (le_of_eq (congrArg₂ (· + ·)
        (filters_equal _ _ _ _ fun _ => Iff.rfl) (filters_equal _ _ _ _ fun _ => Iff.rfl)))
        (hu.trans (le_of_eq (filters_equal _ _ _ _ fun _ => Iff.rfl)))) short
  dsimp only
  rw [← grid_eq_public_slots position step input order N L.distinct_input_leaves slots fit]
  obtain ⟨H,inst,term,words,eqv⟩ :=
    exists_privateBundle_terms position route (fun _ => le_rfl) sites copies
  refine ⟨H,inst,term,words,?_⟩
  intro E _ values x
  refine (eqv E values (fun p _ => x p.1 p.2)).trans ?_
  exact Finset.prod_congr rfl fun i _ => BooleanLayout.powerTags_value c weighted values (x i)

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridDirectory

/-! # One private box directory for all copies at an initial grid cell

The directory orders its fine sites by their original names. It stores each site's local
factor once and uses one public repeat record for the bottom bundle. Actual `Packet.factor`
and `Packet.fieldList` word lengths bound its private description.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Finset
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)
variable {m n s : ℕ} (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Ascending fine site names among the sites retained in this cell. -/
noncomputable def siteList : List {v : N.Site // cell v = c} := by
  let order := (Function.Embedding.subtype (fun v => cell v = c)).trans siteID
  letI := LinearOrder.lift' order order.injective
  exact List.ofFn ((Fintype.orderIsoFinOfCardEq _ rfl).toEquiv)

omit [Fintype P] in
@[simp] theorem siteList_length :
    (siteList N cell c siteID).length = Fintype.card {v : N.Site // cell v = c} := List.length_ofFn

omit [Fintype P] in
@[simp] theorem mem_siteList (v : {v : N.Site // cell v = c}) :
    v ∈ siteList N cell c siteID := by
  unfold siteList
  rw [List.mem_ofFn]
  exact Equiv.surjective _ v

variable (rules : ∀ v : {v : N.Site // cell v = c}, Rule N v.val)

/-- Each local factor occurs exactly once in the stored one-copy description. -/
noncomputable def factors : List Factor :=
  (siteList N cell c siteID).map (fun v => ruleFactor N cell c edgeID portID v (Fintype.equivFin _) (rules v))

/-- The private one-copy box is repeated by one public record at the actual per-copy
assignment stride. A unary factor can refer to copy-indexed report bits outside the box. -/
noncomputable def directory (copies : ℕ) : Directory where
  boxes := [factors N cell c siteID edgeID portID rules]
  records := [.box 0 0 copies (stride N cell c)]
  reportedCounts := []

/-- Reading the public repeat record visits each stored factor at its own copy offset. -/
theorem directory_occurrences (copies : ℕ) :
    (directory N cell c siteID edgeID portID rules copies).occurrences =
      (List.range copies).flatMap (fun i => (siteList N cell c siteID).map fun v =>
        (⟨ruleFactor N cell c edgeID portID v (Fintype.equivFin _) (rules v),
          i*stride N cell c,i⟩ : Occurrence)) := by
  simp [Directory.occurrences,directory,factors,List.map_map,Function.comp_def]

private theorem mapM_present {A B : Type} (xs : List A) (f : A → Option B) :
    (xs.mapM f).isSome = true ↔ ∀ x ∈ xs, (f x).isSome = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : f x with
    | none => simp [List.mapM_cons,h,Option.pure_def]
    | some y =>
      cases hr : xs.mapM f with
      | none => simp_all [List.mapM_cons,Option.pure_def]
      | some ys => simp_all [List.mapM_cons,Option.pure_def]

/-- A cell's complete private pass condition checks every fine Boolean factor and
reported unary use in every actual copy of the physical bundle. -/
theorem directory_accepts (copies : ℕ) (bank : ℕ → Bool) :
    ((directory N cell c siteID edgeID portID rules copies).observations bank).isSome = true ↔
      ∀ i < copies, ∀ v : {v : N.Site // cell v = c},
        accepts N cell c edgeID portID v bank (i*stride N cell c) i (rules v) = true := by
  rw [Directory.observations,mapM_present,directory_occurrences]
  simp only [List.mem_flatMap,List.mem_range,List.mem_map,forall_exists_index,and_imp]
  constructor
  · intro hh i hi v
    have hp := hh _ i hi v (mem_siteList N cell c siteID v) rfl
    rw [observe_rule] at hp
    simpa using hp
  · rintro h _ i hi v _ rfl
    rw [observe_rule]
    simp [h i hi v]

/-- The entire private one-copy payload takes at most one length word plus fourteen
words per fine site. It is stored once at any positive or zero repeat count. -/
theorem box_words_le (degree : ∀ v : {v : N.Site // cell v = c}, Fintype.card (CellBox.Lane N v.val) ≤ 3) :
    (Packet.fieldList Packet.factor (factors N cell c siteID edgeID portID rules)).length ≤
      1 + 14*Fintype.card {v : N.Site // cell v = c} := by
  unfold Packet.fieldList factors
  rw [List.length_cons,List.length_flatMap,List.map_map]
  have hh := List.sum_le_sum (l := siteList N cell c siteID) (g := Function.const _ 14)
    (fun v _ => factor_words_le N cell c edgeID portID v (Fintype.equivFin _) (degree v) (rules v))
  simp only [List.map_const,List.sum_replicate,siteList_length,nsmul_eq_mul] at hh
  rw [Nat.add_comm 1, Nat.mul_comm 14]
  apply Nat.succ_le_succ
  convert! hh using 1

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochRoundFinish

/-!
# Final motion and site realization of an actual pack

The length-to-site coefficient is fixed before the finite length alphabet.
The site budget is chosen before that alphabet as well. All bounds on width,
incidence, and retained public or expanded records refer to the same motion
and to the same algebraic pack, including its unchanged coefficient tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Cover BorderVNP.Cover.Frame BorderVNP.Shortening BorderVNP.Crossing Finset
open scoped Classical

/-- The final physical site realization. Its type pins the underlying tensor to the given
input segment pack. The level loss and all concentration and record factors are uniform
over cover depth and network size. -/
theorem final_site_rounding :
    ∃ C ≥ (0:ℝ), ∀ (I : Type) [Fintype I] (h : ℝ), ∃ L > (0:ℝ),
    (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) → s ∈ allowedMoves I L) ∧
    ∀ {T : Type} [Fintype T] (r : T → ℝ), (∀ j, 0 ≤ r j) → (∀ j, 4*r j ≤ 1) → (∀ j, r j ≤ h) →
    ∃ (a m N H : ℕ) (u : Fin m → SL) (hu : ∀ i, Clears (u i) a),
    ∀ d {D : ℕ} {P R : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits R)
      (pos : p.layout.Site → SurfaceHost I (d+2+2*a)) (ch : p.layout.Edge → Bool)
      (tag : Wires p ch → T),
      (∀ e : Wires p ch, dist (pos (p.layout.src e.val)) (pos (p.layout.dst e.val)) = r (tag e)) →
    ∃ (σ : I → Fin m) (s : SiteRoutes p I (d+1) L),
      let moved (v : p.layout.Site) := productMotion (d+2) (Equiv.refl _) (fun k => hu (σ k)) (pos v)
      (∀ v k, s.site v k = roundedSite (d+1) (moved v k)) ∧
      (∀ e, s.active e ↔ ch e ∧ productAddress (d+1) (moved (p.layout.src e)) ≠
        productAddress (d+1) (moved (p.layout.dst e))) ∧
      s.nonlocalWidth ≤ Fintype.card I*C*chargedLength p.layout pos ch ∧
      s.incidenceConcentration ≤ 2*N*tileConcentration (midpointMass (by omega) pos ch) ∧
      ∀ (ex : Bool) (prior payload : p.layout.Site → ℕ) (M : ℕ),
        (∀ t, localRecords p.layout ex prior payload (fun v => (fun k =>
          addressAt (d+2+2*a) (by omega) (pos v k)) = t) ≤ M) →
        ∀ t, localRecords p.layout ex prior payload (fun v => reduceMove (d+1) (s.origin v) = t) ≤ H*M := by
  classical
  obtain ⟨C,hC,hchoose⟩ := finite_site_rounding_bounds
  refine ⟨C,hC,?_⟩
  intro I _ h
  obtain ⟨L,hL,hgen,hroutes⟩ := rounded_site_routes (I := I) h
  refine ⟨L,hL,hgen,?_⟩
  intro T _ r hr h4 hlen
  obtain ⟨a,m,u,hu,hn⟩ := hchoose r hr h4
  obtain ⟨N,select⟩ := hn (I := I) (max h 0)
  obtain ⟨H,hload⟩ := final_round_record_bounds a I
  refine ⟨a,m,N,H,u,hu,?_⟩
  intro d D P R _ bits p pos ch tag he
  let w (e : Wires p ch) := (p.layout.width e.val : ℝ)
  let center (e : Wires p ch) := surfaceMidpoint (pos (p.layout.src e.val)) (pos (p.layout.dst e.val))
  let ends (b : Wires p ch × Bool) := pos (endAt p.layout b.1.val b.2)
  have hab (e : Wires p ch) (k : I) : dist (ends (e,false) k) (ends (e,true) k) ≤ r (tag e) :=
    (PiLp.dist_apply_le _ _ k).trans_eq (he e)
  have hne (b : Wires p ch × Bool) (k : I) : dist (center b.1 k) (ends b k) ≤ max h 0 := by
    apply (PiLp.dist_apply_le (center b.1) (ends b) k).trans
    obtain ⟨e,t⟩ := b
    have hh := hlen (tag e)
    have hm := surfaceMidpoint_dist (pos (p.layout.src e.val)) (pos (p.layout.dst e.val))
    rw [he e] at hm
    cases t
    · change dist _ (pos (p.layout.src e.val)) ≤ _
      rw [hm.1]; linarith [hr (tag e),le_max_left h 0]
    · change dist _ (pos (p.layout.dst e.val)) ≤ _
      rw [hm.2]; linarith [hr (tag e),le_max_left h 0]
  obtain ⟨σ,hwidth,hinc⟩ := select d tag w (fun _ => Nat.cast_nonneg _) (fun e k => center e k)
    (fun b k => ends b k) hab hne
  let moved (v : p.layout.Site) := productMotion (d+2) (Equiv.refl _) (fun k => hu (σ k)) (pos v)
  have hshort (e : p.layout.Edge) (hc : ch e) : dist (moved (p.layout.src e)) (moved (p.layout.dst e)) ≤ h :=
    (productMotion_dist_le _ _ _ _ _).trans ((he ⟨e,hc⟩).le.trans (hlen (tag ⟨e,hc⟩)))
  obtain ⟨s,hs,hc,hsites⟩ := hroutes p moved ch hshort
  obtain ⟨hb,hx⟩ := final_wire_identities moved ch s hs hc
  refine ⟨σ,s,hsites,hc,?_,?_,?_⟩
  · rw [hb,← length_as_sum pos ch]
    simpa [← he,w,ends,endAt,moved,productMotion] using hwidth
  · unfold SiteRoutes.incidenceConcentration
    rw [hx]
    convert! hinc using 1
  · intro ex prior payload M hM t
    simp only [hs]
    have hz := hload d (fun k => u (σ k)) (fun k => hu (σ k)) p.layout pos prior payload ex M hM t
    simp only [surfaceAddress_roundedSite] at hz
    convert! hz using 2

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochRoundInputGeometry

/-!
# Finite relative catalogs of the exact starting subdivision

The relative site alphabet contains the origin and the catalog hop ends.
An oriented catalog segment and one common integral translation recover
both physical cable endpoints and their selected midpoint. At every
sufficiently deep level the cable has its exact positive catalog length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Shortening BorderVNP.Shortening.Catalog BorderVNP.Crossing BorderVNP.Epoch Finset
open scoped Classical

variable {I P : Type} [Fintype I] {D d : ℕ} {bits : P → ℕ} {R : Type*} [CommSemiring R]
  {L h : ℝ} {p : Pack D P bits R}

/-- Oriented segment type of one fixed catalog hop. -/
noncomputable def hopType (hh : 0 < h) (t : Hop I L h) : SegmentType I where
  center := (framedHop hh t).center
  direction := (framedHop hh t).direction
  unit := (framedHop hh t).unit
  radius := hopLength h t.1 / 2
  positive := half_pos (hopLength_bounds hh t.1).1

/-- The finite normalized site catalog, including all inserted equality sites. -/
noncomputable def startingSites (I : Type) [Fintype I] (L h : ℝ) : Finset (HyperbolicHost I) :=
  insert (normalize (productOrigin I)) (univ.image (fun t : Hop I L h => normalize (hopPosition t 1)))

/-- Site locations of the real starting network are in the fixed relative site alphabet. -/
theorem initial_site_catalog (s : SiteRoutes p I d L) (hh : 0 < h) (v : (s.initialPlacedPack hh).pack.layout.Site) :
    relative d ((s.initialPlacedPack hh).site v) ∈ startingSites I L h := by
  classical
  rcases v with v | ⟨e,j⟩
  · change relative d (productProjection _ (translatePoint _ (productOrigin I))) ∈ _
    rw [relative_projection,normalize_translate]
    exact mem_insert_self _ _
  · by_cases he : s.active e
    · change relative d (s.physical h (.inr ⟨e,j⟩)) ∈ _
      rw [s.physical_equality he,relative_projection,normalize_translate]
      exact mem_insert_of_mem (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
    · have hj := j.isLt
      simp [routes,he] at hj

/-- One cutoff works for all depths, all inputs and all active subdivided cables. Each
entry identifies its two true endpoints and its true selected midpoint by a single
common tile translation, and realizes the exact catalog length. -/
theorem initial_framed_catalog (I : Type) [Fintype I] {L h : ℝ} (hh : 0 < h) :
    ∃ l, ∀ d, l ≤ d+1 → ∀ {D : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} [CommSemiring R]
      {p : Pack D P bits R} (s : SiteRoutes p I d L),
      let initial := s.initialPlacedPack hh
      ∀ e : initial.pack.layout.Edge, initial.charged e = true →
      ∃ (t : Hop I L h) (a : I → gamma 1),
        productProjection (d+1) (translatePoint a (hopType hh t).ends.1) = initial.site (initial.pack.layout.src e) ∧
        productProjection (d+1) (translatePoint a (hopType hh t).ends.2) = initial.site (initial.pack.layout.dst e) ∧
        productProjection (d+1) (translatePoint a (hopType hh t).center) = initial.midpoint e ∧
        dist (initial.site (initial.pack.layout.src e)) (initial.site (initial.pack.layout.dst e)) =
          2*(hopType hh t).radius ∧ 2*(hopType hh t).radius ≤ h := by
  obtain ⟨l,hl⟩ := eventually_hop_length (I := I) (L := L) hh
  refine ⟨l,?_⟩
  intro d hd D P bits R _ p s initial e he
  rcases e with ⟨c,j⟩
  change s.active c = true at he
  let t : Hop I L h := (s.step c he,⟨j.val,s.hop_index he j⟩)
  let a := s.origin (p.layout.src c)
  have ha := s.physical_source he j
  have hb := s.physical_target he j
  have hleft : (hopType hh t).ends.1 = hopPosition t 0 := (framedHop hh t).first
  have hright : (hopType hh t).ends.2 = hopPosition t 1 := (framedHop hh t).last
  refine ⟨t,a,?_,?_,?_,?_,?_⟩
  · rw [hleft]; exact ha.symm
  · rw [hright]; exact hb.symm
  · change _ = if he' : s.active c then _ else _
    simp only [he,reduceDIte]
    rfl
  · change dist (s.physical h ((p.layout.subdivide (s.routes h)).src ⟨c,j⟩))
      (s.physical h ((p.layout.subdivide (s.routes h)).dst ⟨c,j⟩)) = 2*(hopType hh t).radius
    rw [ha,hb]
    exact (hl (d+1) hd a t).trans (by change _ = 2*(hopLength h t.1/2); ring)
  · change 2*(hopLength h t.1/2) ≤ h
    linarith [(hopLength_bounds hh t.1).2]

private theorem center_to_first (t : SegmentType I) : dist t.center t.ends.1 = t.radius := by
  have zero : productLine t.direction 0 = productChart 0 := by
    ext1 i
    change tangentLine (unitDirection (t.direction i)) (0 * ‖t.direction i‖) = tangentChart 0
    simp [tangentLine]
  have hc := (congrArg (shiftTo t.center) zero).trans (shiftTo_chart_zero _)
  calc
    _ = dist (shiftTo t.center (productLine t.direction 0))
        (shiftTo t.center (productLine t.direction (-t.radius))) := congrArg (fun x => dist x _) hc.symm
    _ = _ := by rw [(shiftTo_isometry _).dist_eq,dist_productLine,zero_sub,neg_neg,abs_of_pos t.positive,t.unit,mul_one]

/-- The physical input of the prepared epoch satisfies its full three-part catalog predicate
at every sufficiently deep level, uniformly in the starting site pack. -/
theorem initial_placedAt (I : Type) [Fintype I] {L h : ℝ} (hh : 0 < h) :
    ∃ floor, ∀ d, floor ≤ d+1 → ∀ {D : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} [CommSemiring R]
      {p : Pack D P bits R} (s : SiteRoutes p I d L),
        PlacedAt (startingSites I L h) h (s.initialPlacedPack hh) := by
  obtain ⟨l,hl⟩ := initial_framed_catalog (L := L) I hh
  refine ⟨l,?_⟩
  intro d hd D P bits R _ p s
  refine ⟨s.initial_site_catalog hh,?_,?_⟩
  · intro e he
    obtain ⟨t,_,_,_,_,hdist,hlen⟩ := hl d hd s e he
    exact hdist.le.trans (hlen.trans (by linarith))
  · intro e he
    obtain ⟨t,a,hs,_,hm,hdist,_⟩ := hl d hd s e (((s.initialPlacedPack hh).active_iff _).mp he).1
    rw [hdist,← hm,← hs]
    apply (productProjection_dist_le _ _ _).trans
    rw [(translatePoint_isometry a).dist_eq,center_to_first]
    linarith

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenCatalogEpoch

/-!
# One physical shortening epoch over a finite path of prepared catalogs

Once each finite relative catalog has a geometric stage preparation, no
step witness or physical program has to be supplied by the input packs.
The path, cumulative depth drop and stage coefficients are fixed before
the fan-in. The output bounds and exact public histories belong to a
single program installed on the actual leaves at the given deep level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Cover Epoch Filter Topology PlacedStep
open scoped Classical

variable {I P : Type} [Fintype I] {D m k b : ℕ} [NeZero D] {K : Type*} [Field K]
    {bits : P → ℕ} {e : PaidIdentity K D m} {hCap hSaving ν : ℝ}

namespace StagePath

variable (path : StagePath b e I hCap hSaving ν)

/-- The actual cover depths of the entire prepared path starting at the
specified high level, including a last word reserved for the site motion. -/
def depths (last high : ℕ) : ℕ → ℕ :=
  let word := fun i => (path.pattern i).word
  Levels.level word (high - Levels.totalDrop word last) last

/-- A single high-level threshold checks every intermediate depth floor and
the chosen floor for the final site motion. -/
def threshold (last lastFloor : ℕ) : ℕ := Levels.totalDrop (fun i => (path.pattern i).word) last +
  (lastFloor + ∑ i, (path.pattern i).floor)

/-- Actual admissible public states on the chosen path of quotient levels. -/
abbrev State (P : Type) (bits : P → ℕ) (k last high j : ℕ) :=
  {p : PlacedPack D (Port k P j) (width bits k j) K I (path.depths last high j) //
    Catalog.PlacedAt (path.catalog j) hCap p}

/-- Every such deep input level admits one actual, measured, directly stored
program with all tile counts bounded by the original product tile count. -/
theorem program_at_start (last lastFloor high : ℕ) (hhigh : path.threshold last lastFloor ≤ high)
    (hk : 0 < k) :
    path.depths last high 0 = high ∧
    lastFloor ≤ high - Levels.totalDrop (fun i => (path.pattern i).word) last ∧
    (∀ j, Fintype.card (I → Deck (path.depths last high j+1)) ≤ Fintype.card (I → Deck (high+1))) ∧
    ∃ F : Program (B := fun i => (path.pattern i).Bin) e (fun n (p : path.State P bits k last high n) => p.val),
      (∀ i c, Nonempty (Measurements (F.step i c) hk hSaving ν (path.pattern i).meanFactor
        (path.pattern i).motionFactor)) ∧
      ∀ i c q, (F.advance i c q).val = (F.step i c).result e q := by
  let word := fun i => (path.pattern i).word
  let terminal := high - Levels.totalDrop word last
  obtain ⟨hstart,hlast,hfloor⟩ := Levels.of_start word last lastFloor (fun i => (path.pattern i).floor) hhigh
  refine ⟨hstart,hlast,fun j => ?_,path.exists_program terminal last hk hfloor⟩
  exact (Levels.tiles_le_start word I terminal last j).trans_eq (congrArg (fun n =>
    Fintype.card (I → Deck (n+1))) hstart)

end StagePath

/-- The quantitative epoch on arbitrary actual placed input leaves. Each
stage's input measurements and output catalog closure follow from a single
preparation selected for that relative catalog, before the integer fan-in
and absolute cover levels. No numerical step estimates are inputs. -/
theorem exists_catalog_epoch (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ hSaving : ℝ, 0 < hSaving ∧
    ∀ L A : ℝ, 0 ≤ L → 0 ≤ A → ∃ b : ℕ, 0 < b ∧
    ∀ (hCap : ℝ) (initial : Finset (HyperbolicHost I)),
    (∀ S, Nonempty (StageTemplate e I hCap hSaving ν S)) →
    ∃ path : StagePath b e I hCap hSaving ν, path.catalog 0 = initial ∧
    ∀ Cin Cout : ℝ, 0 ≤ Cin → 0 ≤ Cout →
    ∃ weight : ℝ, 0 < weight ∧ ∃ E : ℝ, 0 < E ∧ ∀ᶠ k : ℕ in atTop, ∃ _hk : 0 < k,
    ∀ {P : Type} {bits : P → ℕ} (last lastFloor high : ℕ), path.threshold last lastFloor ≤ high →
      ∃ F : Program (B := fun i => (path.pattern i).Bin) e (fun n (p : path.State P bits k last high n) => p.val),
        (∀ i c q, (F.advance i c q).val = (F.step i c).result e q) ∧
        ∀ (M : ℝ), 0 ≤ M → ∀ a : Leaves k (path.State P bits k last high 0) b,
          allLeaves (fun p => p.val.length ≤ M * L ∧ p.val.concentration ≤ M * (Cin/weight)) b a →
          ∀ q : (F.system.histories b le_rfl a).Index,
          let out := ((F.system.layer b).state ((F.system.histories b le_rfl a).term q)).val
          (A*out.length + weight*Cout*out.concentration) / (k : ℝ)^b ≤
            M/2 + E * Fintype.card (I → Deck (high+1)) := by
  obtain ⟨ν,hν,hSaving,hh,epoch⟩ := exists_physical_epoch (I := I) e hm
  refine ⟨ν,hν,hSaving,hh,?_⟩
  intro L A hL hA
  obtain ⟨b,hb,calibrate⟩ := epoch L A hL hA
  refine ⟨b,hb,?_⟩
  intro hCap initial prepare
  obtain ⟨path,hpath⟩ := exists_prepared_path (StageTemplate e I hCap hSaving ν)
    (fun _ t => t.nextSites) prepare b initial
  refine ⟨path,hpath,?_⟩
  intro Cin Cout hin hout
  obtain ⟨weight,hw,E,hE,event⟩ := calibrate (fun i => (path.pattern i).Bin)
    (fun i => (path.pattern i).meanFactor) (fun i => (path.pattern i).motionFactor) Cin Cout
    (fun i => (path.pattern i).nonneg.1) (fun i => (path.pattern i).nonneg.2) hin hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [event] with k h
  obtain ⟨hk,h⟩ := h
  refine ⟨hk,?_⟩
  intro P bits last lastFloor high hhigh
  obtain ⟨_,_,vol,F,measured,stored⟩ := StagePath.program_at_start (P := P) (bits := bits) path last lastFloor high hhigh hk
  refine ⟨F,stored,?_⟩
  intro M hM a ha q
  exact h (StagePath.depths path last high) (fun n (p : StagePath.State path P bits k last high n) => p.val)
    F M _ hM (Nat.cast_nonneg _) (fun i => by exact_mod_cast vol (i.val+1)) measured a ha q

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochChoosePlaced

/-! # One joint motion choice for the actual child packs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Crossing Epoch Framed Hecke PackMotions Packing
open scoped Classical BorderVNP.Epoch.Cube


variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- Transporting a chosen source midpoint to an equal level leaves the
measured tile concentration equal to that of the original placed pack. -/
theorem cast_active_midpoint_concentration {d l : ℕ} (hl : d+1 = l) (hlpos : 0 < l)
    {P : Type} {bits : P → ℕ} {K : Type*} (p : PlacedPack D P bits K (Cube D) d) :
    tileConcentration (tileMass (fun c : {c : p.pack.layout.Edge // p.active c = true} =>
      fun k => addressAt l hlpos (levelCast hl (p.midpoint c.val) k)) (fun c => (p.pack.layout.width c.val : ℝ))) =
      p.concentration := by
  subst l
  exact p.active_midpoint_concentration p.active p.active_iff

/-- The variance radius used to choose independent whole-pack motions is a
uniform constant times the actual stored midpoint norm of each child. -/
theorem child_sample_energy (n : ℕ) :
    ∃ N : ℕ, ∀ d {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
      (child : Fin copies → PlacedPack D P bits K (Cube D) ((d+1)+2*n))
      (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites (d := d+1) (n := n) child)),
      (∀ i (c : (child i).pack.layout.Edge), (child i).active c = true →
        dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
          dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) →
      ∀ i (s : PackSample (lattice 1) elliptic (Cube D) (d+2) n),
      (Fintype.card (Cube D → Deck (d+2)) : ℝ) * binEnergy (fun a =>
        (SeedIntervals.count (child i).pack.layout
          (B.tag (d := d+2) (n := n) (fun j => (child j).pack) (fun j => (child j).active) L.kind L.lift i s) a : ℝ)) ≤
        ((N:ℝ)*(child i).concentration)^2 := by
  obtain ⟨N,H⟩ := B.tracked_sample_energy n
  refine ⟨N,?_⟩
  intro d copies P bits K child L hm i s
  let input := fun i => (child i).pack
  let act := fun i => (child i).active
  let eq := Nat.add_right_comm (d+1) (2*n) 1
  let tracked (w : Active input act) := levelCast eq ((child w.1).midpoint w.2.val)
  have ht (w : Active input act) : dist (tracked w) (childSites (d := d+1) (n := n) child w.1
      ((input w.1).layout.src w.2.val)) ≤
      dist (childSites (d := d+1) (n := n) child w.1 ((input w.1).layout.src w.2.val))
      (childSites (d := d+1) (n := n) child w.1 ((input w.1).layout.dst w.2.val))/2 := by
    simpa only [tracked,childSites,levelCast_dist] using hm w.1 w.2.val w.2.property
  have HB := H d input act (childSites (d := d+1) (n := n) child) L tracked ht i s
  exact HB.trans_eq (congrArg (fun z : ℝ => ((N:ℝ)*z)^2)
    (cast_active_midpoint_concentration eq (by omega) (child i)))

/-- There is one physical sample for each entire child that satisfies the
scaled bin deviation of (6.2). The old child midpoint norms alone determine
the error, after fixing the word depth and the prepared catalog. -/
theorem choose_child_samples (n : ℕ) :
    ∃ N : ℕ, ∀ d {copies : ℕ} [NeZero copies] {P : Type} {bits : P → ℕ} {K : Type*}
      (child : Fin copies → PlacedPack D P bits K (Cube D) ((d+1)+2*n))
      (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites (d := d+1) (n := n) child)),
      (∀ i (c : (child i).pack.layout.Edge), (child i).active c = true →
        dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
          dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) →
      ∀ X ≥ (0:ℝ), (∀ i, (child i).concentration ≤ X) →
      let input := fun i => (child i).pack
      let moved := B.tag (d := d+2) (n := n) input (fun i => (child i).active) L.kind L.lift
      ∃ ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (d+2) n,
        Real.sqrt (Fintype.card (Cube D → Deck (d+2))) *
          Real.sqrt (binEnergy (fun a => SeedIntervals.count (parallelPacks input).layout (jointBin input moved ω) a / copies -
            binMean input moved (sampleProb (d+2) n) a)) ≤ ((N:ℝ)*X)/Real.sqrt copies := by
  obtain ⟨N,H⟩ := B.child_sample_energy n
  refine ⟨N,?_⟩
  intro d copies _ P bits K child L hm X hX hc input moved
  apply choose_motions input moved (sampleProb (d+2) n)
    (fun i s => ((sampleProb_probability (d+2) n i).1 s).le) (fun i => (sampleProb_probability _ _ i).2)
    (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hX)
  intro i s
  exact (H d child L hm i s).trans (pow_le_pow_left₀
    (mul_nonneg (Nat.cast_nonneg N) (child i).nonneg.2) (mul_le_mul_of_nonneg_left (hc i) (Nat.cast_nonneg N)) 2)

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenRetainedLoadStep

/-!
# Retained records of a chosen shortening step

The prior records and private payload are attached to the actual sites of the
histogram-selected output. The sewing bound uses all records of the moved input,
including both ends of uncharged cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PlacedStep

open Crossing Cover Epoch SeedIntervals CombiningStep Packing
open scoped Classical

variable {D m d d' k : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] [Fintype P] {bits : P → ℕ}
    {child : Fin k → PlacedPack D P bits K I d} (s : PlacedStep m B d' child)
    (e : PaidIdentity K D m) (q : s.Index e)

/-- Prior records on retained input sites of this particular output histogram. -/
noncomputable def resultPrior (prior : ∀ i, (child i).pack.layout.Site → ℕ) :
    (s.result e q).pack.layout.Site → ℕ :=
  let p := parallelPacks fun i => (child i).pack
  sewnPrior e (blocks p.layout s.bin s.perm m) (p := pieces (m := m) p s.bin s.perm)
    (partition p.layout s.bin s.perm m) (bundle p.layout s.bin s.perm m s.positive) q
    (fun v => prior v.1 v.2)

/-- Retained private data and the new term-table uses in this output histogram. -/
noncomputable def resultPayload (payload : ∀ i, (child i).pack.layout.Site → ℕ) :
    (s.result e q).pack.layout.Site → ℕ :=
  let p := parallelPacks fun i => (child i).pack
  sewnPayload e (blocks p.layout s.bin s.perm m) (p := pieces (m := m) p s.bin s.perm)
    (partition p.layout s.bin s.perm m) (bundle p.layout s.bin s.perm m s.positive) q
    (fun v => payload v.1 v.2)

/-- Output cost in the actual tile containing each site, in descriptor or expanded mode. -/
noncomputable def resultLocalRecords (expanded : Bool)
    (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (o : I → Deck (d'+1)) : ℕ :=
  localRecords (s.result e q).pack.layout expanded (s.resultPrior e q prior) (s.resultPayload e q payload)
    (fun v => productTileName d' ((s.result e q).site v) = o)

/-- A fixed sewing constant controls the records of every chosen profile once the
tile cap on the moved disjoint union is known. The midpoint and center conditions
are exactly those satisfied by the prepared-bin placements. -/
theorem placed_result_localRecords (hm : 0 < m) (h ν : ℝ) (hh : 0 ≤ h) (hν : 0 ≤ ν) :
    ∃ C : ℕ, ∀ {d d' k : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K I d) (s : PlacedStep m B d' child),
      s.placed.fits _ s.bin s.perm s.positive h ν →
      ∀ oldMid : (parallelPacks fun i => (child i).pack).layout.Edge → SurfaceHost I (d'+1),
      (∀ c a, s.bin c = some a → a.1 = productTileName d' (oldMid c) ∧
        dist (oldMid c) (s.placed.old ((parallelPacks fun i => (child i).pack).layout.src c)) ≤
          dist (s.placed.old ((parallelPacks fun i => (child i).pack).layout.src c))
            (s.placed.old ((parallelPacks fun i => (child i).pack).layout.dst c)) / 2) →
      (∀ a, (s.perm 0 a).1 = productTileName d' (s.placed.project a (s.placed.chart a).center)) →
      ∀ (q : s.Index e) (expanded : Bool) (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (M : ℕ),
      (∀ o, localRecords (parallelPacks fun i => (child i).pack).layout expanded
        (fun v => prior v.1 v.2) (fun v => payload v.1 v.2) (fun v => productTileName d' (s.placed.old v) = o) ≤ M) →
      ∀ o, 1 + s.resultLocalRecords e q expanded prior payload o ≤ C * (1+M) := by
  obtain ⟨C,cap⟩ := physical_quotient_record_cap (I := I) (B := B) e hm h ν hh hν
  refine ⟨C,?_⟩
  intro d d' k P _ bits child s fits mid hmid hctr q ex prior payload M hmoved o
  exact cap d' _ s.bin s.perm s.positive s.placed fits mid hmid hctr q ex _ _ M hmoved o

end Shortening.PlacedStep

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed PackMotions CombiningStep Packing
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K]
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (e : PaidIdentity K D m)

/-- Prepared labels and the chosen whole-pack samples discharge the midpoint and
center hypotheses for the record cap of every actual output histogram. -/
theorem placed_result_localRecords (hm : 0 < m) {ν : ℝ} (hh : 0 ≤ h) (hν : 0 ≤ ν) :
    ∃ C : ℕ, ∀ {d n k : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n)),
      let input := fun i => (child i).pack
      let active := fun i => (child i).active
      let sites := childSites child
      ∀ (L : Labels B input active sites) (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
        (g : Placement (m := m) (parallelPacks input) (jointBin input (B.tag input active L.kind L.lift) ω)
          (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart) (Cube D) (SurfaceHost (Cube D) (d+1))),
      g.old = movedOld input ω sites →
      g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart →
      g.project = (fun a => tileProject a.1) →
      g.fits _ _ _ (fun _ => true) h ν →
      let step := B.placedStep child L ω g
      ∀ (q : step.Index e) (expanded : Bool) (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (M : ℕ),
      (∀ o, localRecords (parallelPacks input).layout expanded (fun v => prior v.1 v.2)
        (fun v => payload v.1 v.2) (fun v => productTileName d (movedOld input ω sites v) = o) ≤ M) →
      ∀ o, 1 + step.resultLocalRecords e q expanded prior payload o ≤ C * (1+M) := by
  obtain ⟨C,cap⟩ := PlacedStep.placed_result_localRecords (I := Cube D) (B := B.Bin) e hm h ν hh hν
  refine ⟨C,?_⟩
  intro d n k P _ bits child input active sites L ω g hold hchart hproject fits step q ex prior payload M hload o
  obtain ⟨mid,addr,hmid,hctr⟩ := B.physical_midpoints input active sites L ω g hold hchart hproject
  apply cap child step fits mid (fun c a hc => (hmid c a hc).2) hctr q ex prior payload M _ o
  intro t
  change localRecords (parallelPacks input).layout ex _ _ (fun v => productTileName d (g.old v) = t) ≤ M
  rw [hold]
  exact hload t

/-- The records of the actual chosen profile are bounded directly in terms of
the largest input tile load. The constant is fixed before the cover depth, the
fan-in, the input packs and all the sampled motions and histograms. -/
theorem result_localRecords_of_children (n : ℕ) (hm : 0 < m) {ν : ℝ} (hh : 0 ≤ h) (hν : 0 ≤ ν) :
    ∃ C : ℕ, ∀ d {k : ℕ} [NeZero k] {P : Type} [Fintype P] {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K (Cube D) ((d+1)+2*n)),
      let input := fun i => (child i).pack
      let active := fun i => (child i).active
      let sites := childSites child
      ∀ (L : Labels B input active sites) (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+2) n)
        (g : Placement (m := m) (parallelPacks input) (jointBin input (B.tag input active L.kind L.lift) ω)
          (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart) (Cube D) (SurfaceHost (Cube D) (d+2))),
      g.old = movedOld input ω sites →
      g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart →
      g.project = (fun a => tileProject a.1) →
      g.fits _ _ _ (fun _ => true) h ν →
      let step := B.placedStep child L ω g
      ∀ (q : step.Index e) (expanded : Bool) (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (M : ℕ),
      (∀ i t, localRecords (child i).pack.layout expanded (prior i) (payload i)
        (fun v => productTileName ((d+1)+2*n) ((child i).site v) = t) ≤ M) →
      ∀ o, 1 + step.resultLocalRecords e q expanded prior payload o ≤ C * k * (1+M) := by
  obtain ⟨C,cap⟩ := B.placed_result_localRecords e hm hh hν
  obtain ⟨N,move⟩ := moved_children_localRecords D n
  refine ⟨C*(1+N),?_⟩
  intro d k _ P _ bits child input active sites L ω g hold hchart hproject fits step q ex prior payload M hin o
  have moved := move d child ω prior payload ex M hin
  have bound := cap child L ω g hold hchart hproject fits q ex prior payload (N*k*M) moved o
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hbase : 1 ≤ (1+N)*k := by simpa using Nat.mul_le_mul (show 1 ≤ 1+N by omega) hk
  have hinc : N*k ≤ (1+N)*k := Nat.mul_le_mul_right k (by omega)
  calc
    _ ≤ C * (1+N*k*M) := bound
    _ ≤ C * ((1+N)*k + (1+N)*k*M) :=
      Nat.mul_le_mul_left C (Nat.add_le_add hbase (Nat.mul_le_mul_right M hinc))
    _ = _ := by ring

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSpecializedDenseStep

/-! # Specialized profile expansion in the serializer's actual row order

The native stage sorts all incoming cables by stable row ID before choosing
interval endpoints. Apply the crossing on that very layout, then reindex
the successor by its physical output storage. All layouts and history
indices belong to the reference field, whereas the scalar entries used by
the private tables can lie in the finite field of the chosen branch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseReplay

open Crossing Shortening Adaptive Packing PackedHistoryCircuit.Normalized
open scoped BigOperators Classical

set_option maxHeartbeats 2000000

variable {D m k d next exp : ℕ} [NeZero D] {I P B : Type} [Fintype I] [Fintype B]
    {bits : P → ℕ} {Team Param Gadget K E : Type} [Fintype Team] [Fintype Param]
    [Field K] [Field E] {child : Fin k → PlacedPack D P bits K I d}

variable (s : Stage m B next child) (input : ∀ i, Tracked Team Param Gadget exp (child i).pack.layout)

/-- Merge the child tags with the child index retained on every power position. -/
noncomputable def merged : Tracked (Fin k × Team) Param Gadget exp (raw child).layout :=
  ⟨Network.parallelTables (fun i => (child i).pack.layout) (fun i => (input i).tags),
    PowerWords.parallel (fun i => (input i).tags) (fun i => (input i).words)⟩

/-- The tagged input at the slots where the public interval allocator reads it. -/
noncomputable def ordered : Tracked (Fin k × Team) Param Gadget exp s.input.layout :=
  (Storage.dense (raw child).layout s.slot).tracked (merged input)

variable (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

/-- The tags and full power words on the sorted-stage output at this public profile. -/
noncomputable def stageOutput (q : s.Index e) :
    Tracked (Fin k × Team) Param Gadget exp (s.result e q).pack.layout := by
  let tags := ordered s input
  let src : Pack D (Fin k × P) (fun z => bits z.2) (Entry Param Gadget) := ⟨s.input.layout,tags.tags⟩
  exact ⟨(roundTags src s.label s.perm (e.specialize y hy) pos s.orient (0,false) q).table,
    roundWords src s.label s.perm (e.specialize y hy) pos s.orient (0,false) tags.words q⟩

/-- Sum of the actual sorted-profile outputs over the specialized field. -/
theorem stage_sum (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports fun z : Fin k × P => bits z.2) :
    (∏ i, ((input i).valued values).tensor (fun p => x (i,p))) =
      ∑ q : s.Index e, ((stageOutput s input e y hy pos q).valued values).tensor x := by
  let tags := ordered s input
  let src : Pack D (Fin k × P) (fun z => bits z.2) (Entry Param Gadget) := ⟨s.input.layout,tags.tags⟩
  refine (Network.parallel_value (fun i => (child i).pack.layout)
    (fun i v z p => interpret values ((input i).tags v z p)) x).symm.trans ?_
  refine ((Storage.dense (raw child).layout s.slot).tracked_tensor (merged input) values x).symm.trans ?_
  refine (roundTags_sum src s.label s.perm (e.specialize y hy) pos s.orient (0,false) values lookup x).trans ?_
  apply Finset.sum_congr _ (fun _ _ => rfl)
  exact congrArg (@Fintype.elems (s.Index e)) (Subsingleton.elim _ _)

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryDenseProgram

/-! # Adaptive physical histories with sorting before every cut

The system performs the actual dense-input step on every selected child
tuple. Saving the result under new sparse names is a distinct operation.
The tensor sum below retains the public histogram enumeration of this
two-sided use of stable cable rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Packing Shortening Shortening.Adaptive
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    (e : PaidIdentity K D m)
    (view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))

/-- The physical choice type at a node, before storage in the adaptive state. -/
def Choice (i : Fin b) (c : Fin k → A i.val)
    (s : Stage m (B i) (depth (i.val+1)) (fun a => view i.val (c a))) := s.Index e

/-- The attained physical output before it is saved in the next state. -/
noncomputable def physicalOutput (i : Fin b) (c : Fin k → A i.val)
    (s : Stage m (B i) (depth (i.val+1)) (fun a => view i.val (c a)))
    (hist : Choice (B := B) e view i c s) :
    PlacedPack D (Port k P (i.val+1)) (width bits k (i.val+1)) K I (depth (i.val+1)) :=
  s.result e hist

/-- A finite-height state machine with dependent branch indices and a certified save. -/
structure StateProgram (A : ℕ → Type*) (k b : ℕ)
    (Action : ∀ (i : Fin b), (Fin k → A i.val) → Type*)
    (Index : ∀ i c, Action i c → Type*)
    (Saved : ∀ i c s, Index i c s → A (i.val+1) → Prop) where
  /-- The public operation for the given tuple of actual child states. -/
  stage : ∀ i c, Action i c
  /-- New state of each attained branch. -/
  advance : ∀ i c, Index i c (stage i c) → A (i.val+1)
  /-- Physical storage correctness on that branch. -/
  sound : ∀ i c q, Saved i c (stage i c) q (advance i c q)

/-- A stored pack has the tensor, charged length, and concentration of the actual output. -/
def Saved (i : Fin b) (c : Fin k → A i.val)
    (s : Stage m (B i) (depth (i.val+1)) (fun a => view i.val (c a)))
    (q : Choice (B := B) e view i c s) (x : A (i.val+1)) : Prop :=
  let y := physicalOutput (B := B) e view i c s q
  (∀ a, (view (i.val+1) x).pack.tensor a = y.pack.tensor a) ∧
    (view (i.val+1) x).length = y.length ∧ (view (i.val+1) x).concentration = y.concentration

/-- The finite-height adaptive state machine for physical cuts after input normalization. -/
abbrev Program := StateProgram A k b
  (fun (i : Fin b) (c : Fin k → A i.val) => Stage m (B i) (depth (i.val+1)) (fun a => view i.val (c a)))
  (Choice (B := B) e view) (Saved (B := B) e view)

namespace Program

variable {e view} (F : Program (B := B) e view)

/-- The saved state retains the physical successor tensor pointwise. -/
theorem tensor (i : Fin b) (c : Fin k → A i.val) (q : Choice (B := B) e view i c (F.stage i c)) :
    ∀ x, (view (i.val+1) (F.advance i c q)).pack.tensor x = ((F.stage i c).result e q).pack.tensor x :=
  (F.sound i c q).1

/-- The saved state retains the physical successor's charged length. -/
theorem length (i : Fin b) (c : Fin k → A i.val) (q : Choice (B := B) e view i c (F.stage i c)) :
    (view (i.val+1) (F.advance i c q)).length = ((F.stage i c).result e q).length :=
  (F.sound i c q).2.1

/-- The saved state retains the physical successor's midpoint concentration. -/
theorem concentration (i : Fin b) (c : Fin k → A i.val) (q : Choice (B := B) e view i c (F.stage i c)) :
    (view (i.val+1) (F.advance i c q)).concentration = ((F.stage i c).result e q).concentration :=
  (F.sound i c q).2.2

/-- Adaptive state transitions enumerate exactly the dense-input crossing choices. -/
noncomputable def system : System k b A where
  choose j hj c := ⟨(F.stage ⟨j,hj⟩ c).Index e,inferInstance,F.advance ⟨j,hj⟩ c⟩

/-- The step identity and the actual storage adapter prove the adaptive tensor invariant. -/
theorem exact : F.system.Exact (fun n a => (view n a).pack) := by
  intro j hj c x
  let i : Fin b := ⟨j,hj⟩
  apply ((F.stage i c).tensor_sum e x).trans
  exact Finset.sum_congr (congrArg (@Finset.univ ((F.stage i c).Index e)) (Subsingleton.elim _ _))
    fun q _ => (F.tensor i c q x).symm

/-- Reconstructing and summing every adaptive histogram on the sorted layouts computes
the tensor product of the original leaves with their original free ports. -/
theorem tensor_histories (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n) (x : Ports (width bits k n)) :
    (parallelLeaves (fun a => (view 0 a).pack) n a).tensor x =
      ∑ q, (view n ((F.system.layer n).state ((F.system.histories n hn a).term q))).pack.tensor x :=
  F.system.tensor_histories _ F.exact n hn a x

/-- Concrete sorted-layout program with an additional dense save of each attained output.
The second sort is purely a storage reindexing and does not change the first allocation. -/
noncomputable def ofDenseClosed
    (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (stage : ∀ (i : Fin b) (c : Fin k → Adaptive.Program.Prepared good i.val),
      Stage m (B i) (depth (i.val+1)) (fun a => (c a).val))
    (capacity : ∀ (i : Fin b) (c : Fin k → Adaptive.Program.Prepared good i.val), (stage i c).Index e → ℕ)
    (number : ∀ (i : Fin b) (c : Fin k → Adaptive.Program.Prepared good i.val) (q : (stage i c).Index e),
      ((stage i c).result e q).pack.layout.Edge ↪ Fin (capacity i c q))
    (closed : ∀ (i : Fin b) (c : Fin k → Adaptive.Program.Prepared good i.val) (q : (stage i c).Index e),
      good (i.val+1) (((stage i c).result e q).dense (number i c q))) :
    Program (B := B) e (fun n (a : Adaptive.Program.Prepared good n) => a.val) where
  stage := stage
  advance i c q := ⟨((stage i c).result e q).dense (number i c q),closed i c q⟩
  sound i c q := ⟨((stage i c).result e q).dense_tensor (number i c q),
    ((stage i c).result e q).dense_length (number i c q),
    ((stage i c).result e q).dense_concentration (number i c q)⟩

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSpecializedHistory

/-! # Exact finite-field expansion over fixed reference-field histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Replay

open Crossing Shortening Adaptive Packing PlacedStep
open scoped BigOperators Classical

set_option maxHeartbeats 2000000

universe u

variable {k steps exp D m : ℕ} [NeZero D] {I P Team Param Gadget K E : Type}
    [Fintype I] [Fintype Team] [Fintype Param] [Field K] [Field E]
    {bits : P → ℕ} {A : ℕ → Type u} {B : Fin steps → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ} {e : PaidIdentity K D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}

/-- Enumerate the ordered batch of original team positions at this stage. -/
local instance specializedReplayPortFinite {n : ℕ} : Fintype (Port k Team n) := batchFinite k Team n

variable (F : Adaptive.Program (B := B) e view) (save : ProgramStorage F) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

/-- Reuse the actual successor storage bijection from the reference program
after applying its joint profile with the specialized crossing tables. -/
noncomputable def specializedMove :
    PublicTransition F.system (fun n a => (view n a).pack.layout) Team Param Gadget exp :=
  fun n hn c tags q =>
    (save ⟨n,hn⟩ c q).tracked (Tracked.specializedOutput e y hy pos (F.step ⟨n,hn⟩ c) tags q)

/-- All local sums are exact on the very same saved layouts and histograms. -/
theorem specializedMove_exact (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i) :
    PublicTransition.Exact F.system (fun n a => (view n a).pack.layout)
      (specializedMove (Team := Team) (Param := Param) (exp := exp) F save y hy pos) values := by
  intro n hn c tags x
  let i : Fin steps := ⟨n,hn⟩
  refine (Tracked.sum_specializedOutput e y hy pos (F.step i c) tags values lookup x).trans ?_
  apply Finset.sum_congr _ (fun q _ => (Storage.tracked_tensor (save i c q)
    (Tracked.specializedOutput e y hy pos (F.step i c) tags q) values x).symm)
  exact congrArg (@Fintype.elems ((F.step i c).Index e)) (Subsingleton.elim _ _)

/-- The tagged table for a complete history selected over the reference field. -/
noncomputable def specializedReplay (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (t : Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a)
    (q : (F.system.histories n hn a).Index) :
    Tracked (Port k Team n) Param Gadget exp (view n (state F n hn a q)).pack.layout :=
  publicReplay F.system _ (specializedMove F save y hy pos) n hn a t q

/-- Specialization may be chosen after the public program. The reference-field
geometric estimates and the finite-field tensor identity have identical
indices and preserve every private assignment and original power word. -/
theorem sum_specializedReplay (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (t : Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a)
    (x : Ports (width bits k n)) :
    inputValue (fun a => (view 0 a).pack.layout) values n a t x =
      ∑ q, ((specializedReplay F save y hy pos n hn a t q).valued values).tensor x :=
  sum_publicReplay F.system _ _ values (specializedMove_exact F save y hy pos values lookup) n hn a t x

end Diagonal.CellEntries.Replay

end BorderVNP
end Computability
end OAI

end
