module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0080
public import OAI.Computability.BorderVNP.PlaneProof.S0096
public import OAI.Computability.BorderVNP.PlaneProof.S0029
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import OAI.Computability.BorderVNP.PlaneProof.S0095
public import Mathlib.Topology.Covering.Basic
public import OAI.Computability.BorderVNP.PlaneProof.S0089
public import OAI.Computability.BorderVNP.PlaneProof.S0090
public import OAI.Computability.BorderVNP.PlaneProof.S0097
public import OAI.Computability.BorderVNP.PlaneProof.S0082

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CoverFrameDisintegration

/-!
# Product Haar law in position and angular coordinates

In the upper-half-plane trivialization, a left translation of the frame group acts by a
hyperbolic isometry on positions and by a position-dependent rotation on each circle.
Thus hyperbolic area times angular Haar pushes forward to a Haar measure on frames.
Restricting to the exact position tile and normalizing gives the independent laws used
for the ideal epoch counts in Section 6.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory UpperHalfPlane Hecke Set
open scoped ENNReal Pointwise

local instance angular_isHaar : Epoch.angularHaar.IsHaarMeasure := by
  unfold Epoch.angularHaar
  infer_instance

/-- Haar measure in upper-half-plane position and rotation coordinates, with normalized
circle fiber. -/
noncomputable def frameVolume : Measure SL :=
  ((volume : Measure ℍ).prod Epoch.angularHaar).map frameCoordinates.symm

/-- Left matrix multiplication preserves the product expression for frame Haar. -/
instance frameVolume_leftInvariant : frameVolume.IsMulLeftInvariant := by
  constructor
  intro g
  let T (p : ℍ × Circle) := (g • p.1, spinCoordinate (g * p.1.toSL2R) * p.2)
  have hp : MeasurePreserving T ((volume : Measure ℍ).prod Epoch.angularHaar)
      ((volume : Measure ℍ).prod Epoch.angularHaar) := by
    apply (measurePreserving_plane_action g).skew_product (g := fun (z : ℍ) (w : Circle) =>
      spinCoordinate (g * z.toSL2R) * w)
    · apply Continuous.measurable
      exact (continuous_spinCoordinate.comp (continuous_const.mul
        (continuous_toSL2R.comp continuous_fst))).mul continuous_snd
    · exact Filter.Eventually.of_forall fun x =>
        (measurePreserving_mul_left Epoch.angularHaar (spinCoordinate (g*x.toSL2R))).map_eq
  have hcomm : (g * ·) ∘ frameCoordinates.symm = frameCoordinates.symm ∘ T := by
    funext p
    apply frameCoordinates.injective
    exact (translate_frameCoordinates g p).trans (frameCoordinates.apply_symm_apply _).symm
  rw [frameVolume, Measure.map_map (measurable_const_mul _) frameCoordinates.symm.continuous.measurable,
    hcomm, ← Measure.map_map frameCoordinates.symm.continuous.measurable hp.measurable, hp.map_eq]

/-- The explicit product-coordinate measure is Haar on the real frame group. -/
instance frameVolume_isHaar : frameVolume.IsHaarMeasure where
  lt_top_of_isCompact K hK := by
    rw [frameVolume, Measure.map_apply frameCoordinates.symm.continuous.measurable hK.isClosed.measurableSet]
    exact (frameCoordinates.symm.isClosedEmbedding.isCompact_preimage hK).measure_lt_top
  toIsOpenPosMeasure := frameCoordinates.symm.continuous.isOpenPosMeasure_map frameCoordinates.symm.surjective

/-- The full frame tile with every angle at each of the selected positions. -/
def positionFrameTile (l : ℕ) : Set SL := (fun g : SL => g • I) ⁻¹' planeTile l

/-- Restriction and normalization of frame Haar on this tile gives precisely the product
of normalized hyperbolic area with the uniform angular coordinate. -/
theorem frameVolume_disintegration (l : ℕ) :
    (((volume : Measure ℍ) (planeTile l))⁻¹ • frameVolume).restrict (positionFrameTile l) =
      ((positionLaw l).prod Epoch.angularHaar).map frameCoordinates.symm := by
  have htile : frameCoordinates.symm ⁻¹' positionFrameTile l = planeTile l ×ˢ univ := by
    ext p
    change (p.1.toSL2R * spin p.2) • I ∈ planeTile l ↔ p.1 ∈ planeTile l ∧ p.2 ∈ (univ : Set Circle)
    simp [mul_smul, spin_fixes_I]
  have hm : MeasurableSet (positionFrameTile l) := (exact_position_frame_tile l).1
  rw [Measure.restrict_smul, frameVolume, Measure.restrict_map frameCoordinates.symm.continuous.measurable
    hm, htile, ← Measure.prod_restrict, Measure.restrict_univ,
    positionLaw, Measure.prod_smul_left, Measure.map_smul _ frameCoordinates.symm.continuous.measurable.aemeasurable]

/-- The quotient measure is the image of independent position and circle samples, using
the actual tile representatives and the actual quaternion lattice. -/
theorem quotient_frame_disintegration (l : ℕ) :
    tileHaar (frameGroup (l+1)) (((volume : Measure ℍ) (planeTile l))⁻¹ • frameVolume)
      (positionFrameTile l) =
      ((positionLaw l).prod Epoch.angularHaar).map (coset (frameGroup (l+1)) ∘ frameCoordinates.symm) := by
  have hq : Measurable (coset (frameGroup (l+1))) :=
    measurable_quotient_mk' (s := QuotientGroup.rightRel (frameGroup (l+1)))
  rw [tileHaar, frameVolume_disintegration, Measure.map_map hq frameCoordinates.symm.continuous.measurable]

/-- The normalized ambient Haar measure assigns mass one to the exact position frame tile. -/
theorem positionFrameTile_mass (l : ℕ) :
    (((volume : Measure ℍ) (planeTile l))⁻¹ • frameVolume) (positionFrameTile l) = 1 := by
  have h := congrArg (fun μ : Measure SL => μ univ) (frameVolume_disintegration l)
  simpa [Measure.map_apply frameCoordinates.symm.continuous.measurable] using h

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzCovering

/-!
# The covering property at every positive output level

A fixed level has a strictly positive local injectivity radius at each point:
only finitely many units move that point a distance at most one, and none of the
nonidentity units fix it. The surjective quaternion motion is locally isometric,
open, and (between compact surfaces) a topological covering map.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Matrix UpperHalfPlane Topology BorderVNP.Cover.Frame

private theorem positive_displacement (l : ℕ) (o : ℍ) :
    ∃ t : ℝ, 0 < t ∧ ∀ u : gamma (l+1), u ≠ 1 → t ≤ dist (gammaSL (l+1) u • o) o := by
  classical
  let f (u : gamma (l+1)) := dist (gammaSL (l+1) u • o) o
  have hf := finite_movers (l+1) (isCompact_singleton (x := o)) (ProperSpace.isCompact_closedBall o 1)
  let s := hf.toFinset.erase 1
  let t := insert (1 : ℝ) (s.image f)
  have h1 : (1 : ℝ) ∈ t := Finset.mem_insert_self _ _
  have hne : t.Nonempty := ⟨1,h1⟩
  have hpos (y : ℝ) (hy : y ∈ t) : 0 < y := by
    rcases Finset.mem_insert.mp hy with rfl|hs
    · norm_num
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hs
      exact dist_pos.mpr (fun h => (Finset.mem_erase.mp hu).1 (eq_one_of_fix u o h))
  refine ⟨t.min' hne,hpos _ (t.min'_mem hne),?_⟩
  intro u hu
  by_cases h : f u ≤ 1
  · have hmem : u ∈ s := Finset.mem_erase.mpr ⟨hu,hf.mem_toFinset.mpr ⟨gammaSL (l+1) u • o,
        ⟨o,rfl,rfl⟩,h⟩⟩
    exact t.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmem))
  · exact (t.min'_le _ h1).trans (le_of_not_ge h)

/-- Each point of each positive level has a ball lifted isometrically from the plane. -/
theorem exists_isometry_projectPoint (l : ℕ) (o : ℍ) : ∃ r : ℝ, 0 < r ∧
    Isometry (fun z : Metric.closedBall o r => projectPoint (l+1) z.val) := by
  obtain ⟨t,ht,hm⟩ := positive_displacement l o
  refine ⟨t/5,by positivity,Isometry.of_dist_eq ?_⟩
  intro x y
  change orbitDistance (l+1) x.val y.val = dist x.val y.val
  refine le_antisymm (dist_projectPoint_le _ _ _) ?_
  obtain ⟨u,hu⟩ := orbitDistance_attained (l+1) x.val y.val
  rw [hu]
  by_cases h : u = 1
  · simp [h]
  · by_contra! hc
    have hx : dist x.val o ≤ t/5 := x.2
    have hy : dist y.val o ≤ t/5 := y.2
    have hxy := dist_triangle x.val o y.val
    rw [dist_comm o y.val] at hxy
    have hmove := dist_triangle (gammaSL (l+1) u • o) (gammaSL (l+1) u • y.val) o
    rw [dist_smul,dist_comm o y.val] at hmove
    have hshort := dist_triangle (gammaSL (l+1) u • y.val) x.val o
    rw [dist_comm (gammaSL (l+1) u • y.val) x.val] at hshort
    linarith [hm _ h]

/-- The induced motion is a local isometry at every positive output level. -/
theorem surfaceMotion_local_isometry {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (o : Surface (d+1+2*a)) : ∃ r : ℝ, 0 < r ∧
    Isometry (fun z : Metric.closedBall o r => surfaceMotion hg (d+1) z.val) := by
  induction o using Quotient.inductionOn with
  | _ o =>
    obtain ⟨r,hr,hiso⟩ := exists_isometry_projectPoint d (g • o)
    refine ⟨r,hr,Isometry.of_dist_eq ?_⟩
    intro x y
    obtain ⟨p,hp,he⟩ := (project_closedBall _ o r).ge x.property
    obtain ⟨q,hq,hf⟩ := (project_closedBall _ o r).ge y.property
    change dist (surfaceMotion hg (d+1) x.val) (surfaceMotion hg (d+1) y.val) = dist x.val y.val
    refine le_antisymm (surfaceMotion_dist_le _ _ _ _) ?_
    rw [← he,← hf,surfaceMotion_project,surfaceMotion_project]
    have hp' : g • p ∈ Metric.closedBall (g • o) r := by change dist (g • p) (g • o) ≤ r; rwa [dist_smul]
    have hq' : g • q ∈ Metric.closedBall (g • o) r := by change dist (g • q) (g • o) ≤ r; rwa [dist_smul]
    exact (dist_projectPoint_le _ _ _).trans_eq ((dist_smul g p q).symm.trans
      (hiso.dist_eq ⟨_,hp'⟩ ⟨_,hq'⟩).symm)

/-- The induced quotient motion is open at every level. -/
theorem surfaceMotion_open {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    IsOpenMap (surfaceMotion hg d) := by
  intro s hs
  apply Metric.isOpen_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨r,hr,hsr⟩ := Metric.isOpen_iff.mp hs x hx
  refine ⟨r/2,half_pos hr,?_⟩
  intro z hz
  have hm := (surfaceMotion_closedBall hg d x (r/2)).ge (Metric.ball_subset_closedBall hz)
  obtain ⟨w,hw,rfl⟩ := hm
  exact ⟨w,hsr ((Metric.closedBall_subset_ball (half_lt_self hr)) hw),rfl⟩

/-- The local isometries define an actual covering map of compact surfaces. -/
theorem surfaceMotion_covering {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    IsCoveringMap (surfaceMotion hg (d+1)) := by
  have hc : Continuous (surfaceMotion hg (d+1)) := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    simpa using surfaceMotion_dist_le hg (d+1)
  apply isLocalHomeomorph_iff_isCoveringMap.mp
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨r,hr,hi⟩ := surfaceMotion_local_isometry hg d x
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, .of_continuous_injective_isOpenMap
    (hc.comp continuous_subtype_val) ?_ ((surfaceMotion_open hg (d+1)).domRestrict Metric.isOpen_ball)⟩
  intro u v he
  have h := hi.injective (a₁ := ⟨u.val,Metric.ball_subset_closedBall u.2⟩)
    (a₂ := ⟨v.val,Metric.ball_subset_closedBall v.2⟩) he
  exact Subtype.ext (congrArg (fun w : Metric.closedBall x r => w.val) h)

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenCanonicalPlacement

/-!
# Slotwise canonical placement for a real combined pack

Oriented segment data record the two actual endpoints in the chart of their
midpoint tile. Sorted pooling can only select old segments whose direction
bin is the indicated signed permutation of the seed. The canonical
representative therefore gives the required terminal tolerance for every
slot, with each tile projecting its own local lift to the quotient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CanonicalPlacement

open Epoch Crossing SeedIntervals CombiningStep Set
open scoped Classical

variable {D : ℕ} {T S : Type} {window : Set (HyperbolicHost (Cube D))} {η : ℝ}

/-- A single oriented segment in the tile coordinates that are actually tested. -/
structure Segment (T S : Type) (window : Set (HyperbolicHost (Cube D))) where
  /-- Actual midpoint tile, after any post-translation. -/
  tile : T
  /-- Relative length/speed class of this segment. -/
  kind : S
  /-- The midpoint represented in the tie-resolved base tile. -/
  center : HyperbolicHost (Cube D)
  /-- Product unit tangent at the represented midpoint. -/
  direction : Direction D ℂ
  /-- The center lies in the compact window used to construct the relative bins. -/
  mem : center ∈ window
  /-- The oriented tangent has unit product norm. -/
  norm : ‖direction‖ = 1

variable (r : S → ℝ) (C : ∀ s, BinChart D window (r s) η)

/-- The product-tile address followed by the relative class and its bin. -/
abbrev Address (T : Type) := T × (Σ s, Fin (C s).bins)

/-- Determine the public bin of an oriented cable. -/
def address (y : Segment T S window) : Address r C T :=
  (y.tile,⟨y.kind,(C y.kind).code (y.center,y.direction)⟩)

/-- The direction permutations act solely on the relative bin. -/
def perm (j : Fin D) : Equiv.Perm (Address r C T) :=
  (Equiv.refl T).prodCongr (Equiv.sigmaCongrRight (fun s => (C s).perm j))

/-- Every seed in a tile uses the corresponding canonical representative. -/
noncomputable def chart (a : Address r C T) : SeedChart (Cube D) D :=
  (C a.2.1).seed a.2.2

/-- A classified segment in the appropriate signed bin can attach both of its terminals. -/
theorem hook_bound (a : Address r C T) (j : Fin D) (y : Segment T S window)
    (hy : address r C y = perm r C j a) (neg : Bool) :
    dist (endpoint y.center y.direction (r y.kind) neg) ((chart r C a).atTerminal (j,neg)) ≤
      η * (chart r C a).radius := by
  rcases a with ⟨t,s,b⟩
  rcases y with ⟨t',s',c,v,hc,hv⟩
  change ((t', ⟨s',(C s').code (c,v)⟩) : Address r C T) = (t,⟨s,(C s).perm j b⟩) at hy
  have hkind := congrArg (fun a : Address r C T => a.2.1) hy
  change s' = s at hkind
  subst s'
  have hcode := Sigma.mk.inj_iff.mp (congrArg Prod.snd hy)
  change dist (endpoint c v (r s) neg) ((C s).seed b |>.atTerminal (j,neg)) ≤ η * r s
  rw [BinChart.terminal_eq]
  exact (C s).close b j c hc v hv (eq_of_heq hcode.2) neg

variable {P : Type*} {bits : P → ℕ} {K Q : Type*} [PseudoMetricSpace Q] {m : ℕ} [NeZero D]
    (p : Pack D P bits K) (data : p.layout.Edge → Option (Segment T S window))

/-- Inactive cables have no bin and travel intact with their pack. -/
def bin (e : p.layout.Edge) : Option (Address r C T) := (data e).map (address r C)

private theorem selected_data {a : Address r C T}
    (e : ↥((partition p.layout (bin r C p data) (perm r C) m).part a)) :
    ∃ y, data e.val.1 = some y ∧ address r C y = perm r C (direction e.val.2) a := by
  have h := bin_selected p.layout (bin r C p data) (perm r C) m e
  unfold bin at h
  cases he : data e.val.1 with
  | none => simp [he] at h
  | some y => exact ⟨y,rfl,Option.some.inj (by simpa only [he,Option.map_some] using h)⟩

variable [Fintype T] [Fintype S] (old : p.layout.Site → Q)
    (π : T → HyperbolicHost (Cube D) → Q) (nonexpanding : ∀ t u v, dist (π t u) (π t v) ≤ dist u v)

/-- A lifted description realizes both signed slots at their actual quotient sites. -/
structure Realizes : Prop where
  /-- The negative endpoint is the old source slot. -/
  src : ∀ c y, data c = some y → π y.tile (endpoint y.center y.direction (r y.kind) true) = old (p.layout.src c)
  /-- The positive endpoint is the old destination slot. -/
  dst : ∀ c y, data c = some y → π y.tile (endpoint y.center y.direction (r y.kind) false) = old (p.layout.dst c)
  /-- The short segment projects isometrically in its ball. -/
  length : ∀ c y, data c = some y → dist (old (p.layout.src c)) (old (p.layout.dst c)) = 2*r y.kind

variable (realized : Realizes r p data old π)

omit [Fintype T] [Fintype S] in
include nonexpanding realized in
/-- Build the physical placement and the fits certificate together, using
the real interval partition and both endpoint slots of each selected edge. -/
theorem exists_placement {h ν : ℝ} (hr : ∀ s, r s ∈ Icc (0:ℝ) h) (hη : η ≤ ν/4) :
    ∃ g : Placement (m := m) p (bin r C p data) (perm r C) (Cube D) Q,
      g.old = old ∧ g.chart = chart r C ∧ g.project = (fun a => π a.1) ∧
      g.fits p (bin r C p data) (perm r C) (fun _ => true) h ν := by
  let pick {a} (e : ↥((partition p.layout (bin r C p data) (perm r C) m).part a)) :=
    (selected_data r C p data e).choose
  have spec {a} (e : ↥((partition p.layout (bin r C p data) (perm r C) m).part a)) :
      data e.val.1 = some (pick e) ∧ address r C (pick e) = perm r C (direction e.val.2) a :=
    (selected_data r C p data e).choose_spec
  let lift (a : Address r C T) : (layout p.layout (bin r C p data) (perm r C) m).CutPorts
      ((partition p.layout (bin r C p data) (perm r C) m).part a) → HyperbolicHost (Cube D) :=
    Sum.elim (fun e => endpoint (pick e).center (pick e).direction (r (pick e).kind) true)
      (fun e => endpoint (pick e).center (pick e).direction (r (pick e).kind) false)
  refine ⟨{
    old := old
    chart := chart r C
    project := fun a => π a.1
    lift := lift
    nonexpanding := fun a => nonexpanding a.1
    projects := ?_
    bin_length := ?_
    invariant := ?_
  },rfl,rfl,rfl,?_⟩
  · intro a q
    cases q with
    | inl e =>
      have ht : (pick e).tile = a.1 := congrArg Prod.fst (spec e).2
      exact ht ▸ realized.src _ _ (spec e).1
    | inr e =>
      have ht : (pick e).tile = a.1 := congrArg Prod.fst (spec e).2
      exact ht ▸ realized.dst _ _ (spec e).1
  · intro e a hbin
    unfold bin at hbin
    cases he : data e with
    | none => simp [he] at hbin
    | some y =>
      have ha : address r C y = a := Option.some.inj (by simpa only [he,Option.map_some] using hbin)
      subst a
      exact realized.length _ _ he
  · intro j a; rfl
  · refine ⟨fun a => hr a.2.1,?_⟩
    intro a q
    cases q with
    | inl e =>
      exact (hook_bound r C a _ (pick e) (spec e).2 true).trans (mul_le_mul_of_nonneg_right hη (hr a.2.1).1)
    | inr e =>
      exact (hook_bound r C a _ (pick e) (spec e).2 false).trans (mul_le_mul_of_nonneg_right hη (hr a.2.1).1)

end Shortening.CanonicalPlacement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochProfileRecords

/-! # Descriptor and expanded costs of a seed's histogram network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K]

/-- Per-block bound for internal widths and individual table uses, including
the selector word and its histogram checks. -/
noncomputable def profilePayloadBound (e : PaidIdentity K D m) : ℕ :=
  2 * profileWidthBound e + ∑ i, Fintype.card (e.net i).Site

private theorem sum_recordCost {E : Type*} [Fintype E] (exp : Bool) (v : E → ℕ) :
    ∑ i, recordCost exp (v i) = Fintype.card E + if exp then ∑ i, v i else 0 := by
  cases exp <;> simp [recordCost, sum_add_distrib]

/-- Total number of internal descriptors and expanded costs of one actual seed
profile. External hooks will be charged to the old cable ends separately. -/
theorem seed_internal_records_le (e : PaidIdentity K D m) (exp : Bool) (j : ℕ)
    (q : Fin e.count → ℕ) (hq : ∑ i, q i = j) :
    (∑ v, recordCost exp (bankUses e j q v)) +
      2 * (∑ c, recordCost exp ((e.profile j q).width c)) ≤
    profileDescriptorBound e + (if exp then profilePayloadBound e * j else 0) := by
  rw [sum_recordCost, sum_recordCost]
  have he : (∑ c, (e.profile j q).width c) ≤ j * profileWidthBound e := by
    have ht (u : Fin D × Bool) : ‖antipodalPosition u‖ ≤ 1 := by rcases u with ⟨i,b⟩; cases b <;> simp [antipodalPosition]
    have hw := Profile.totalWidth e.net antipodalPosition ht j q hq
    change (∑ c, (Profile.network e.net antipodalPosition ht j q).width c) ≤ _
    rw [hw]
    have hqle (i : Fin e.count) : q i ≤ j :=
      (single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hq
    have hbank : (∑ i, q i * ∑ c, (e.net i).width c) ≤ j * ∑ i, ∑ c, (e.net i).width c := by
      rw [mul_sum]; exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hqle i)
    unfold profileWidthBound
    nlinarith only [hbank,Nat.zero_le (j*(2*D*m))]
  have hcardS : Fintype.card (e.profile j q).Site = Fintype.card (e.profile 0 (fun _ => 0)).Site := rfl
  have hcardE : Fintype.card (e.profile j q).Edge = Fintype.card (e.profile 0 (fun _ => 0)).Edge := rfl
  rw [hcardS,hcardE]
  cases exp with
  | false => simp [profileDescriptorBound]
  | true =>
    simp only [ite_true, profileDescriptorBound, profilePayloadBound]
    linarith only [he, sum_bankUses_le e j q hq]

/-- The retained old end of an inserted hook. -/
noncomputable def oldHookSite {P : Type*} {bits : P → ℕ} (N : Network D P bits) (S : Finset N.Edge)
    (k : N.CutPorts S) : N.Site := (N.cut S).attach (.inr k)

/-- Cost of all retained or exposed old ends at the given site test. -/
noncomputable def endRecords {P : Type*} {bits : P → ℕ} (N : Network D P bits) (exp : Bool)
    (test : N.Site → Prop) : ℕ :=
  testedWidth (fun c => recordCost exp (N.width c)) (fun c => test (N.src c)) +
  testedWidth (fun c => recordCost exp (N.width c)) (fun c => test (N.dst c))

/-- The old ends exposed as hooks form a subset of the old end records. -/
theorem hook_records_le {P : Type*} {bits : P → ℕ} (N : Network D P bits) (S : Finset N.Edge)
    (exp : Bool) (test : N.Site → Prop) :
    (∑ k : N.CutPorts S, if test (oldHookSite N S k) then recordCost exp (N.cutWidths S k) else 0) ≤
      endRecords N exp test := by
  classical
  have side (f : N.Edge → ℕ) : (∑ e : ↥S, f e.val) ≤ ∑ e, f e := by
    rw [Finset.sum_coe_sort]
    exact sum_le_sum_of_subset (subset_univ _)
  rw [Fintype.sum_sum_type (fun k : ↥S ⊕ ↥S =>
    if test (oldHookSite N S k) then recordCost exp (N.cutWidths S k) else 0)]
  exact Nat.add_le_add (side (fun c => if test (N.src c) then recordCost exp (N.width c) else 0))
    (side (fun c => if test (N.dst c) then recordCost exp (N.width c) else 0))

end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenStaticRows

/-!
# Static row numbers for one sewn profile output

Reserve three rectangles over the old cable bands: source hooks, destination
hooks, and retained bands. The new seed cables have one fixed bank rectangle
per seed. These names and capacities are independent of the public histogram.
Unused candidate rows may be padded by the stable-name network presentation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

private def appendRows {X Y : Type} {n m : ℕ} (x : X ↪ Fin n) (y : Y ↪ Fin m) :
    X ⊕ Y ↪ Fin (n+m) := (x.sumMap y).trans finSumFinEquiv.toEmbedding

private def rectRows {X Y : Type} {n m : ℕ} (x : X ↪ Fin n) (y : Y ↪ Fin m) :
    X × Y ↪ Fin (n*m) := (x.prodMap y).trans finProdFinEquiv.toEmbedding

/-- Static band number: tail zero, then a residual and a matched prefix per axis. -/
def bandRow (D : ℕ) : Band D ↪ Fin (2*D+1) where
  toFun
    | none => ⟨0,by omega⟩
    | some (d,false) => ⟨2*d.val+1,by omega⟩
    | some (d,true) => ⟨2*d.val+2,by omega⟩
  inj' := by
    rintro (_ | ⟨i,b⟩) (_ | ⟨j,c⟩) h
    · rfl
    · cases c <;> have he := congrArg Fin.val h <;> dsimp at he <;> omega
    · cases b <;> have he := congrArg Fin.val h <;> dsimp at he <;> omega
    · cases b <;> cases c <;> have he := congrArg Fin.val h <;> dsimp at he
      all_goals first | omega | (congr 3; apply Fin.ext; omega)

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Fixed site template shared by all multiplicities and all histogram tuples. -/
abbrev TemplateSite := Unit ⊕ (Fin D × Bool) ⊕ Σ a, (e.net a).Site

/-- Fixed cable template shared by all multiplicities and all histogram tuples. -/
abbrev TemplateEdge := (Fin D × Bool) ⊕ (Fin e.count × (Fin D × Bool)) ⊕ Σ a, (e.net a).Edge

variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

/-- Site tags in a sewn output, independent of any chosen histogram. -/
abbrev SiteShape (A : Type) := p.layout.Site ⊕ Σ _ : A, TemplateSite e

/-- Cable tags in a sewn output, including both old cut slots and the retained old bands. -/
noncomputable abbrev EdgeShape :=
  let L := layout p.layout bin perm m
  let t := partition p.layout bin perm m
  L.CutPorts t.selected ⊕ {c : L.Edge // c ∉ t.selected} ⊕ Σ _ : A, TemplateEdge e

variable {nSites nEdges nSeeds : ℕ}

/-- Site-row capacity: one row per old site plus the fixed bank template for each seed. -/
abbrev siteCapacity (old seeds : ℕ) := old + seeds * Fintype.card (TemplateSite e)

/-- Cable-row capacity: three band rectangles plus a fixed cable template for each seed. -/
abbrev edgeCapacity (old seeds : ℕ) :=
  let r := old * (2*D+1)
  (r+r) + (r+seeds * Fintype.card (TemplateEdge e))

omit [NeZero D] in
/-- The rectangular cable capacity grows linearly with the numbers of old records and seeds. -/
theorem edgeCapacity_eq (old seeds : ℕ) : edgeCapacity e old seeds =
    3*(2*D+1)*old + Fintype.card (TemplateEdge e)*seeds := by unfold edgeCapacity; ring

/-- Injective static site-row names. Only the fixed paid-identity template is enumerated. -/
noncomputable def siteRows (old : p.layout.Site ↪ Fin nSites) (seed : A ↪ Fin nSeeds) :
    SiteShape e p A ↪ Fin (siteCapacity e nSites nSeeds) :=
  appendRows old ((Equiv.sigmaEquivProd A (TemplateSite e)).toEmbedding.trans
    (rectRows seed (Fintype.equivFin (TemplateSite e)).toEmbedding))

/-- Injective static cable-row names. Choosing new multiplicities never renumbers old or new records. -/
noncomputable def edgeRows (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds) :
    EdgeShape e p bin perm ↪ Fin (edgeCapacity e nEdges nSeeds) :=
  let t := partition p.layout bin perm m
  let r := rectRows old (bandRow D)
  let selected := (Function.Embedding.subtype (fun c => c ∈ t.selected)).trans r
  let retained := (Function.Embedding.subtype (fun c => c ∉ t.selected)).trans r
  let bank := (Equiv.sigmaEquivProd A (TemplateEdge e)).toEmbedding.trans
    (rectRows seed (Fintype.equivFin (TemplateEdge e)).toEmbedding)
  appendRows (appendRows selected selected) (appendRows retained bank)

variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- Every actual output uses these same site and cable shapes. -/
theorem output_shape :
    (output e p bin perm positive first q).layout.Site = SiteShape e p A ∧
      (output e p bin perm positive first q).layout.Edge = EdgeShape e p bin perm := ⟨rfl,rfl⟩

/-- Static public edge rows supplied directly to the padded stable-name adapter. -/
noncomputable abbrev outputRows (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds) :
    (output e p bin perm positive first q).layout.Edge ↪ Fin (edgeCapacity e nEdges nSeeds) :=
  edgeRows e p bin perm old seed

/-- The next allocator reads these exact row integers from the padded output presentation. -/
theorem next_cableName (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
    (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A) (c : EdgeShape e p bin perm) :
    let L := (output e p bin perm positive first q).layout
    let rows := outputRows e p bin perm positive first q old seed
    cableName (Packing.Names.layout L rows dummy) (Packing.Names.slot L rows c) =
      (edgeRows e p bin perm old seed c).val :=
  Packing.Names.cableName_slot _ _ _ _

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenSeedDescriptorEndpoints

/-!
# Names of the two endpoint records of a matched segment

The seed ID, direction and side identify the terminal. The old site name and
source/destination bit identify the retained slot. The two rows share the same
cable name, width and starting ordinal in the common terminal word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing

/-- Public fields identifying one endpoint of a matched piece. -/
structure EndpointRecord where
  /-- Cable descriptor, including its original local offset and common matched ordinal. -/
  wire : CutDescriptor
  /-- Public address of the seed. -/
  seedId : ℕ
  /-- Axis of the terminal pair. -/
  axis : ℕ
  /-- Which end of the old cable this row represents. -/
  source : Bool
  /-- Positive or negative crossing terminal. -/
  side : Bool
  /-- Public name of the retained endpoint's site. -/
  oldSite : ℕ

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ) (siteName : N.Site → ℕ) (positive : N.Edge → Bool)

/-- Serialize the actual old site, seed, direction, sign and interval at a single cut end. -/
noncomputable def endpointRecord (a : A) (d : Fin D)
    (e : {e : N.Edge // bin e = some (perm d a)}) (source : Bool) : EndpointRecord :=
  ⟨descriptor N bin perm m binName e (some (d,true)), binName a, d.val, source,
    if source then positive e.val else !(positive e.val),
    siteName (if source then N.src e.val else N.dst e.val)⟩

/-- The actual cut slot to which one public endpoint record refers. -/
noncomputable def cutSlot (a : A) (d : Fin D) (e : {e : N.Edge // bin e = some (perm d a)})
    (source : Bool) : (layout N bin perm m).CutPorts ((partition N bin perm m).part a) :=
  if source then .inl (prefixEdge N bin perm m a d e).val else .inr (prefixEdge N bin perm m a d e).val

/-- The public site name agrees with the old endpoint's actual attachment in the cut network. -/
theorem endpointRecord_attach (a : A) (d : Fin D) (e : {e : N.Edge // bin e = some (perm d a)})
    (source : Bool) :
    let row := endpointRecord N bin perm m binName siteName positive a d e source
    siteName (((layout N bin perm m).cut ((partition N bin perm m).part a)).attach
      (.inr (cutSlot N bin perm m a d e source))) = row.oldSite := by
  cases source <;> rfl

/-- The axis and sign fields of the record agree with the bundle's actual terminal map. -/
theorem endpointRecord_terminal (a : A) (d : Fin D) (e : {e : N.Edge // bin e = some (perm d a)})
    (source : Bool) :
    let row := endpointRecord N bin perm m binName siteName positive a d e source
    let terminal := (bundle N bin perm m positive a).terminal (cutSlot N bin perm m a d e source)
    (terminal.1.val, terminal.2) = (row.axis, row.side) := by
  cases source <;> rfl

/-- The record's terminal-side field and relative ordinal read the old source or destination
slot, even when the orientation flag reverses the pair of terminals. -/
theorem endpointRecord_gather (a : A) (d : Fin D) (e : {e : N.Edge // bin e = some (perm d a)})
    (source : Bool) (s : Ports ((layout N bin perm m).cutWidths ((partition N bin perm m).part a)))
    (k : Fin ((layout N bin perm m).width (e.val,some (d,true)))) :
    let row := endpointRecord N bin perm m binName siteName positive a d e source
    let b := bundle N bin perm m positive a
    b.gather s (d, row.side) (b.order d ⟨prefixEdge N bin perm m a d e,k⟩) =
      if source then s (.inl (prefixEdge N bin perm m a d e).val) k
      else s (.inr (prefixEdge N bin perm m a d e).val) k := by
  let b := bundle N bin perm m positive a
  let z := (prefixEdge N bin perm m a d e).val
  cases source with
  | false =>
    have h := b.gather_order s z k (!(positive e.val))
    change b.gather s (d, !(positive e.val)) (b.order d ⟨⟨z,rfl⟩, k⟩) = s (.inr z) k
    change b.gather s (d, !(positive e.val)) (b.order d ⟨⟨z,rfl⟩, k⟩) = (if positive e.val = !(positive e.val) then s (.inl z) k else s (.inr z) k) at h
    cases hp : positive e.val <;> simpa only [hp, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      Bool.true_eq_false, ite_false] using h
  | true =>
    have h := b.gather_order s z k (positive e.val)
    change b.gather s (d, positive e.val) (b.order d ⟨⟨z,rfl⟩, k⟩) = s (.inl z) k
    change b.gather s (d, positive e.val) (b.order d ⟨⟨z,rfl⟩, k⟩) = (if positive e.val = positive e.val then s (.inl z) k else s (.inr z) k) at h
    simpa only [ite_true] using h

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryOuter

/-! # Repeated public epochs with the exact Proposition 7.2 history index -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork

variable {K T : ℕ} {A : ℕ → Type*} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]

/-- A finite prefix of the outer profile expansion in Proposition 7.2. -/
def outerSystem (T : ℕ) (epoch : ∀ t, (Fin K → A t) → ProfileSum (A (t+1))) : System K T A :=
  ⟨fun t _ => epoch t⟩

/-- Identical bottom bundles at every leaf. -/
def repeatLeaf {U : Type*} (K : ℕ) (u : U) : (n : ℕ) → Leaves K U n
  | 0 => u
  | n+1 => fun _ => repeatLeaf K u n

private def project {X Y : Type*} (p : ProfileSum X) (f : X → Y) : ProfileSum Y :=
  ⟨p.Index,p.finite,fun q => f (p.term q)⟩

/-- Forgetting only the bookkeeping name gives literally the same dependent profile sum,
including its term map, as the manuscript's recursive packHistory. -/
theorem outer_profiles (bottom : A 0) (epoch : ∀ t, (Fin K → A t) → ProfileSum (A (t+1)))
    (d : ℕ) (hd : d ≤ T) :
    let S := outerSystem T epoch
    project (S.histories d hd (repeatLeaf K bottom d)) (S.layer d).state = packHistory bottom epoch d := by
  intro S
  induction d with
  | zero => rfl
  | succ d ih =>
    change combineProfiles (fun _ : Fin K => project (S.histories d (by omega) (repeatLeaf K bottom d))
      (S.layer d).state) (epoch d) = combineProfiles (fun _ => packHistory bottom epoch d) (epoch d)
    rw [ih (by omega)]

/-- Index equivalence for the true outer pack history after all finite shortening epochs. -/
def outerEquiv (bottom : A 0) (epoch : ∀ t, (Fin K → A t) → ProfileSum (A (t+1))) (d : ℕ) (hd : d ≤ T) :
    ((outerSystem T epoch).histories d hd (repeatLeaf K bottom d)).Index ≃ (packHistory bottom epoch d).Index :=
  Equiv.cast (congrArg ProfileSum.Index (outer_profiles bottom epoch d hd))

private theorem term_cast {U : Type*} {p q : ProfileSum U} (h : p=q) (i : p.Index) :
    q.term ((Equiv.cast (congrArg ProfileSum.Index h)) i) = p.term i := by subst q; rfl

/-- The index equivalence preserves the actual physical pack, even when many profile choices
lead to the same pack. -/
theorem outerEquiv_state (bottom : A 0) (epoch : ∀ t, (Fin K → A t) → ProfileSum (A (t+1)))
    (d : ℕ) (hd : d ≤ T) (q : ((outerSystem T epoch).histories d hd (repeatLeaf K bottom d)).Index) :
    (packHistory bottom epoch d).term (outerEquiv bottom epoch d hd q) = state d hd (repeatLeaf K bottom d) q :=
  term_cast (outer_profiles bottom epoch d hd) q

variable {σ : Type*} [Fintype σ]

/-- Combining the true outer history equivalence with the physical bit verifier gives exactly
one public assignment per Proposition 7.2 summand. The local frame may itself be flatEpoch,
including all subrounds inside each epoch. -/
noncomputable def acceptedOuter (bottom : A 0) (epoch : ∀ t, (Fin K → A t) → ProfileSum (A (t+1)))
    (C : Codec (outerSystem T epoch) G) (rep : Represents A W) (step : Steps K T W G)
    (correct : LocalCorrect C rep step) (f : Frame σ (W 0)) (x : σ → Bool) (h : rep 0 (f.eval x) bottom) :
    (packHistory bottom epoch T).Index ≃
      {g : Slot K G T → Bool // flag step T le_rfl (repeatLeaf K f T) x g = true} := by
  have hl (n : ℕ) : LeafState rep x n (repeatLeaf K bottom n) (repeatLeaf K f n) := by
    induction n with
    | zero => exact h
    | succ n ih => exact fun _ => ih
  exact (outerEquiv bottom epoch T le_rfl).symm.trans
    (acceptedEquiv C rep step correct T le_rfl (repeatLeaf K bottom T) (repeatLeaf K f T) x (hl T))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseFactorCode

/-! # Signed and Boolean observations of the private one-copy boxes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open Profile (data)

/-- Relocate a cell bit port behind the guessed auxiliary prefix. -/
def Port.shift (p : Port) (off : ℕ) : Port := {p with base := off + p.base}

@[simp] theorem Port.atBit_shift (p : Port) (off i k : ℕ) :
    (p.shift off).atBit i k = off + p.atBit i k := by simp [Port.shift, Port.atBit, Nat.add_assoc]

/-- Only the outer usage-bit port is absolute inside a one-copy table; its own
table arguments are relative to the physical base of the box copy. -/
def Factor.shift (off : ℕ) : Factor → Factor
  | .unary i p => .unary i (p.shift off)
  | f => f

private theorem word_offset (ws : List ℕ) (bank : ℕ → Bool) (shift off : ℕ) :
    word bank (ws.map (shift + off + ·)) = word (data shift bank) (ws.map (off + ·)) := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    simp only [List.map_cons, word, ih]
    simp [data, Nat.add_assoc]
    rfl

/-- Physical offsets behind the auxiliary scratch region realize the original
unshifted site-box assignment. -/
theorem Factor.observe_shift (f : Factor) (shift off copy : ℕ) (bank : ℕ → Bool) :
    (f.shift shift).observe bank (shift+off) copy = f.observe (data shift bank) off copy := by
  cases f <;> simp only [Factor.shift, observe, word_offset, Port.atBit_shift]; simp [data, Nat.add_assoc]
  rfl

/-- A local observation updates success and sign, without evaluating the field
coefficient associated with its optional gadget identifier. -/
def updateObservation (obs : Option (Bool × Option ℕ)) (f : Flags) : Flags :=
  ⟨f.ok && obs.isSome, f.minus ^^ (obs.map Prod.fst).getD false⟩

private theorem sign_total (f : Factor) (off copy : NatExpr) (e : List ℕ) (bank : ℕ → Bool) :
    (factorSign off f).eval e bank =
      ((f.observe bank (off.eval e) (copy.eval e)).map Prod.fst).getD false := by
  cases h : f.observe bank (off.eval e) (copy.eval e) with
  | some bg => exact factorSign_correct f off copy e bank bg.1 bg.2 h
  | none =>
    cases f with
    | sign ws rs =>
      apply Bool.eq_false_iff.mpr
      intro ht
      rw [factorSign, rowTest_correct, tableWires_eval] at ht
      simp only [Factor.observe, Option.map_eq_none_iff] at h
      simp [h] at ht
    | _ => rfl

/-- Check the factor and toggle the sign only for a selected negative entry. -/
def factorBody (aux : ℕ) : FactorBody := fun f _ off copy =>
  let g := f.shift aux
  let physical := NatExpr.add (.lit aux) off
  .seq (factorPass physical copy g).guard (factorSign physical g).sign

private theorem factor_acts (aux : ℕ) (f : Factor) (idx off copy : NatExpr) (e : List ℕ) :
    Acts (factorBody aux f idx off copy) e (fun bank st =>
      updateObservation (f.observe (data aux bank) (off.eval e) (copy.eval e)) st) := by
  intro ops st v
  simp only [factorBody, Stmt.expand, List.append_assoc, Term.value_guard, Term.value_sign]
  have hpass := Bool.eq_iff_iff.mpr (factorPass_correct (f.shift aux) (.add (.lit aux) off) copy e (lookup v))
  rw [hpass, sign_total (f.shift aux) (.add (.lit aux) off) copy e (lookup v)]
  simp only [NatExpr.eval, Factor.observe_shift, updateObservation]

/-- The generator scans all repeated one-copy boxes while preserving their actual
order and signs. No expanded list of per-copy factor records is an input. -/
theorem factor_sweep (D : Directory) (aux : ℕ) (e : List ℕ) :
    Acts (sweep (factorBody aux) D.blocks 0) e (fun bank st =>
      D.occurrences.foldl (fun f o => updateObservation (o.factor.observe (data aux bank) o.offset o.copy) f) st) := by
  intro ops f v
  have h := sweep_acts (factorBody aux) D.blocks 0 e
    (fun bank st z => updateObservation (z.1.factor.observe (data aux bank) z.1.offset z.1.copy) st)
    (factor_acts aux) ops f v
  rw [D.blocks_visits] at h
  rw [h]
  congr 1
  conv_rhs => rw [← List.zipIdx_map_fst 0 D.occurrences]
  simp only [List.foldl_map]

/-- Read a particular gadget-position indicator on a physical occurrence. Missing
entries have no selected position and are separately rejected by the validity scan. -/
def selected (id : ℕ) (bank : ℕ → Bool) (o : Occurrence) : Bool :=
  ((o.factor.observe bank o.offset o.copy).bind Prod.snd) == some id

/-- The compiled indicator matches the original occurrence, on both passing and
malformed assignments. -/
theorem factorSelect_total (id aux : ℕ) (f : Factor) (off copy : NatExpr) (e : List ℕ) (bank : ℕ → Bool) :
    (factorSelect (.add (.lit aux) off) id (f.shift aux)).eval e bank =
      selected id (data aux bank) ⟨f, off.eval e, copy.eval e⟩ := by
  apply Bool.eq_iff_iff.mpr
  cases f with
  | gadget wires rows =>
    simp [selected, factorSelect, Factor.shift, Factor.observe, rowTest_correct, NatExpr.eval,
      tableWires_eval, word_offset]
    cases rows[word (data aux bank) (wires.map (off.eval e + ·))]? <;> simp
  | truth wires rows => simp [selected, factorSelect, Factor.shift, Factor.observe, Term.eval]; split <;> simp
  | sign wires rows =>
    simp [selected, factorSelect, Factor.shift, Factor.observe, Term.eval]
    cases rows[word (data aux bank) (wires.map (off.eval e + ·))]? <;> simp
  | unary i p => simp [selected, factorSelect, Factor.shift, Factor.observe, Term.eval]; split <;> simp

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellProfileCost

/-!
# Private execution budget of the profile checker

The estimates count the encoded lengths of the stack scans, including temporary
addresses. The number of loop iterations is separate from the length of the public
loop body. Only bits of the actual selector, cable ranges and auxiliary bank are read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix CellMacro

/-- Bounds on the actual physical wires read by this one profile. All count flags
are in the stated rectangular slabs. Route terms can be out of range on malformed
metadata, so their syntactic flag reads are bounded explicitly as well. -/
structure ReadBound (base off copies : ℕ) (s : CellSparse.Port) (w terms : ℕ) (routes : List Route)
    (A : ℕ) : Prop where
  /-- Reads of all original selector bits. -/
  selector : ∀ i < copies, ∀ k < w, off+s.atBit i k ≤ A
  /-- Reads in the auxiliary slabs initialized by the profile. -/
  flags : ∀ t < terms, ∀ i ≤ copies, ∀ k ≤ copies, address (termBase base copies t) copies i k ≤ A
  /-- Actual reads in each fixed route body, including rejected records. -/
  lanes : ∀ r ∈ routes, ∀ i < copies, ∀ k ≤ copies, ∀ j < r.lanes,
    off+r.original.atBit i j ≤ A ∧ off+r.compact.atBit k j ≤ A ∧
      address (termBase base copies r.term) copies i k ≤ A

private theorem wordIs_nodes («as» : List NatExpr) (j : ℕ) : (wordIs «as» j).nodes = 10*«as».length+1 := by
  induction «as» generalizing j with
  | nil => rfl
  | cons a «as» ih =>
    simp only [wordIs,Term.nodes,Term.nodes_equal,List.length_cons]
    rw [ih]; omega

private theorem wordIs_bounded («as» : List NatExpr) (j : ℕ) (e : List ℕ) (A : ℕ)
    (h : ∀ a ∈ «as», a.eval e ≤ A) : (wordIs «as» j).Bounded e A := by
  induction «as» generalizing j with
  | nil => trivial
  | cons a «as» ih =>
    refine ⟨?_, ih _ (fun x hx => h _ (.tail _ hx))⟩
    rw [Term.bounded_equal]
    exact ⟨h _ List.mem_cons_self,trivial⟩

@[simp] theorem selectTerm_nodes (off : ℕ) (s : CellSparse.Port) (w t : ℕ) (i : NatExpr) :
    (selectTerm off s w t i).nodes = 10*w+1 := by simp [selectTerm,wordIs_nodes]

/-- The match term reads only the declared selector lanes. -/
theorem selectTerm_bounded (off : ℕ) (s : CellSparse.Port) (w t : ℕ) (i : NatExpr) (e : List ℕ)
    (A : ℕ) (h : ∀ k < w, off+s.atBit (i.eval e) k ≤ A) : (selectTerm off s w t i).Bounded e A := by
  apply wordIs_bounded
  intro a ha
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
  exact h k (List.mem_range.mp hk)

/-- A bound for the number of nodes in every expression guarded by a profile record. -/
def maxNodes (w terms : ℕ) := (40*w+40)*(terms+1)

/-- The selector-range guard for each copy reads a disjunction of the allowed codes. -/
theorem rangeGen_work_le (off copies : ℕ) (s : CellSparse.Port) (w terms : ℕ) (e : List ℕ) (A : ℕ)
    (h : ∀ i < copies, ∀ k < w, off+s.atBit i k ≤ A) :
    work (rangeGen off copies s w terms) e ≤ copies*guardCost A (maxNodes w terms) := by
  apply work_loop_le
  intro i hi
  apply Term.work_guard_le
  · apply Term.bounded_any
    intro v hv
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hv
    apply selectTerm_bounded
    exact h i hi
  · rw [Term.nodes_any, List.length_map, List.length_range]
    have hh := sum_map_le ((List.range terms).map fun t => selectTerm off s w t (.index 0)) Term.nodes
      (10*w+1) (fun v hv => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv; simp)
    simp only [List.length_map,List.length_range] at hh
    unfold maxNodes
    nlinarith

/-- One term's rectangular prefix table and its final histogram comparison. -/
theorem termGen_work_le (base off copies : ℕ) (s : CellSparse.Port) (w terms t adv : ℕ) (e : List ℕ)
    (A : ℕ) (hs : ∀ i < copies, ∀ k < w, off+s.atBit i k ≤ A)
    (hf : ∀ i ≤ copies, ∀ k ≤ copies, address (termBase base copies t) copies i k ≤ A) :
    work (termGen base off copies s w t adv) e ≤ ((copies+1)*(copies+1)+1)*guardCost A (maxNodes w terms) := by
  rw [termGen,work_seq]
  have h := generator_work_le (termBase base copies t) copies copies A (maxNodes w terms)
    (selectTerm off s w t) e (fun i hi => selectTerm_bounded _ _ _ _ _ _ _ (hs i hi))
    (by rw [selectTerm_nodes]; unfold maxNodes; nlinarith) hf
  have hz : work ((if adv ≤ copies then flagTerm (termBase base copies t) copies (.lit copies) (.lit adv)
      else .lit false).guard) e ≤ guardCost A (maxNodes w terms) := by
    split <;> rename_i ha <;> apply Term.work_guard_le
    · exact hf copies le_rfl adv ha
    · simp [maxNodes]; nlinarith
    · trivial
    · simp [Term.nodes,maxNodes]; nlinarith
  rw [Nat.succ_mul]
  omega

/-- Rank-mediated lane comparisons use one guard per copy, count candidate and lane. -/
theorem routeGen_work_le (base off copies : ℕ) (s : CellSparse.Port) (w terms : ℕ) (r : Route)
    (e : List ℕ) (A : ℕ) (hs : ∀ i < copies, ∀ k < w, off+s.atBit i k ≤ A)
    (hf : ∀ i < copies, ∀ k ≤ copies, ∀ j < r.lanes, off+r.original.atBit i j ≤ A ∧
      off+r.compact.atBit k j ≤ A ∧ address (termBase base copies r.term) copies i k ≤ A) :
    work (routeGen base off copies s w terms r) e ≤
      (1+copies*(copies+1)*r.lanes)*guardCost A (maxNodes w terms) := by
  let C := guardCost A (maxNodes w terms)
  rw [routeGen, work_seq]
  have hg : work (Term.lit (decide (r.term < terms))).guard e ≤ C :=
    Term.work_guard_le _ _ trivial (by simp [Term.nodes,maxNodes]; nlinarith)
  have hloop := work_loop_le (.lit copies) _ e ((copies+1)*(r.lanes*C)) (fun i hi =>
    work_loop_le (.lit (copies+1)) _ (i::e) (r.lanes*C) (fun k hk =>
      work_loop_le (.lit r.lanes) _ (k::i::e) C (fun j hj =>
        show work (laneTest base off copies s w r).guard (j::k::i::e) ≤ C from by
          change k < copies+1 at hk
          obtain ⟨ha,hb,hc⟩ := hf i hi k (by omega) j hj
          apply Term.work_guard_le
          · simp only [laneTest,Term.implies,Term.Bounded,Term.bounded_equal,bounded_flagTerm,
              portExpr,NatExpr.eval,Port.eval_expr,List.getD_cons_zero,List.getD_cons_succ]
            exact ⟨⟨selectTerm_bounded off s w r.term (.index 2) (j::k::i::e) A (hs i hi),hc⟩,ha,hb⟩
          · simp only [laneTest,Term.implies,Term.nodes,Term.nodes_equal,selectTerm_nodes,nodes_flagTerm]
            unfold maxNodes; nlinarith)))
  change work _ e ≤ copies*((copies+1)*(r.lanes*C)) at hloop
  change _ + _ ≤ (1+copies*(copies+1)*r.lanes)*C
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_assoc]
  omega

/-- Uniform private clock bound for one whole profile. The read span `A` includes
the named ports and the guessed count tables. -/
theorem profileGen_budget_le (base off copies : ℕ) (s : CellSparse.Port) (w : ℕ) (hist : List ℕ)
    (routes : List Route) (e : List ℕ) (A L : ℕ) (hA : ReadBound base off copies s w hist.length routes A)
    (hL : ∀ r ∈ routes, r.lanes ≤ L) :
    budget ((profileGen base off copies s w hist routes).expand e) ≤
      5*(copies + hist.length*((copies+1)*(copies+1)+1) + routes.length*(1+copies*(copies+1)*L))*
        guardCost A (maxNodes w hist.length)+2 := by
  let C := guardCost A (maxNodes w hist.length)
  have hx := rangeGen_work_le off copies s w hist.length e A hA.selector
  have ht := sum_map_le hist.zipIdx (fun p => work (termGen base off copies s w p.2 p.1) e)
    (((copies+1)*(copies+1)+1)*C) (fun p hp => by
      have hh := List.mem_zipIdx_iff_getElem?.mp hp
      obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hh
      exact termGen_work_le base off copies s w hist.length p.2 p.1 e A hA.selector (hA.flags p.2 hi))
  have hr := sum_map_le routes (fun r => work (routeGen base off copies s w hist.length r) e)
    ((1+copies*(copies+1)*L)*C) (fun r h => (routeGen_work_le base off copies s w hist.length r e A
      hA.selector (hA.lanes r h)).trans (Nat.mul_le_mul_right C (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (hL r h)) 1)))
  have hb := budget_le ((profileGen base off copies s w hist routes).expand e)
  change _ ≤ 5*work (profileGen base off copies s w hist routes) e+2 at hb
  simp only [profileGen,work_seq,work_sequence,List.map_map,Function.comp_def] at hb
  simp only [List.length_zipIdx] at ht
  change _ ≤ copies*C at hx
  change _ ≤ 5*(copies+hist.length*((copies+1)*(copies+1)+1)+routes.length*(1+copies*(copies+1)*L))*C+2
  apply hb.trans
  rw [Nat.mul_assoc, Nat.add_mul, Nat.add_mul, Nat.mul_assoc hist.length, Nat.mul_assoc routes.length]
  omega

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellProfileAux

/-!
# Exact summation of a profile checker's private guesses

The flag cube of each term occupies every address in its finite physical
slab. Its bits are forced by the selector word. The profile program can
therefore guess the entire slab, run its actual NAND guards, discard the
flags and continue, with signed multiplicity one on valid data.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open scoped Classical
open CellMacro (Op)

/-- Row-major address of each private prefix flag. This is a bijection
onto the entire allocated contiguous auxiliary block. -/
def flagIndex (copies terms : ℕ) :
    (Fin terms × Fin (copies+1) × Fin (copies+1)) ≃ Fin (auxSize copies terms) :=
  ((Equiv.refl (Fin terms)).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- The physical address used by the checker is its slab base plus the
numeric row-major index, with the candidate count varying fastest. -/
theorem flagAddress (base copies terms : ℕ) (t : Fin terms) (i k : Fin (copies+1)) :
    Prefix.address (termBase base copies t) copies i k =
      base + (flagIndex copies terms (t, i, k)).val := by
  change base + t.val * ((copies + 1) * (copies + 1)) + i.val * (copies + 1) + k.val =
    base + (k.val + (copies + 1) * i.val + ((copies + 1) * (copies + 1)) * t.val)
  ring

/-- The single physical vector of all true prefix-count flags. -/
def canonicalAux (bank : ℕ → Bool) (copies terms : ℕ) (s : Port) (w : ℕ)
    (q : Fin (auxSize copies terms)) : Bool :=
  let z := (flagIndex copies terms).symm q
  decide (earlier bank s w z.1.val z.2.1.val = z.2.2.val)

/-- Each addressed bit in the canonical auxiliary word equals the corresponding flag. -/
theorem canonicalAux_at (bank : ℕ → Bool) (copies terms : ℕ) (s : Port) (w : ℕ)
    (t : Fin terms) (i k : Fin (copies+1)) :
    canonicalAux bank copies terms s w (flagIndex copies terms (t,i,k)) =
      decide (earlier bank s w t i = k) := by
  unfold canonicalAux
  rw [Equiv.symm_apply_apply]

/-- Characterization for a slab at any offset, including a profile row
embedded between other profile or gadget-count rows. -/
theorem accept_iff_aux (dataBank physical : ℕ → Bool) (base copies : ℕ) (s : Port) (w : ℕ)
    (hist : List ℕ) (routes : List Route) (x : Fin (auxSize copies hist.length) → Bool)
    (hx : ∀ q, physical (base + q.val) = x q) :
    Accept dataBank copies s w hist routes (bankFlags physical base copies) ↔
      profileValid dataBank copies s w hist routes ∧ x = canonicalAux dataBank copies hist.length s w := by
  have hg (t : Fin hist.length) (i k : Fin (copies+1)) :
      bankFlags physical base copies t i k = x (flagIndex copies hist.length (t,i,k)) := by
    rw [bankFlags, flagAddress base copies hist.length t i k, hx]
  rw [accept_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h
    funext q
    obtain ⟨⟨t,i,k⟩, rfl⟩ := (flagIndex copies hist.length).surjective q
    rw [canonicalAux_at, ← hg]
    exact h t t.isLt i (Nat.le_of_lt_succ i.isLt) k (Nat.le_of_lt_succ k.isLt)
  · rintro rfl t ht i hi k hk
    let t' : Fin hist.length := ⟨t, ht⟩
    let i' : Fin (copies+1) := ⟨i, Nat.lt_succ_of_le hi⟩
    let k' : Fin (copies+1) := ⟨k, Nat.lt_succ_of_le hk⟩
    exact (hg t' i' k').trans (canonicalAux_at ..)

/-- The checker sees the untouched original assignment after the prepended
slab and reads the guessed vector at its row-major addresses. -/
theorem accept_stack_iff (copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ)
    (routes : List Route) (v : List Bool) (x : Fin (auxSize copies hist.length) → Bool) :
    Accept (data (auxSize copies hist.length) (lookup (List.ofFn x ++ v))) copies s w hist routes
        (bankFlags (lookup (List.ofFn x ++ v)) 0 copies) ↔
      profileValid (lookup v) copies s w hist routes ∧ x = canonicalAux (lookup v) copies hist.length s w := by
  have hd : data (auxSize copies hist.length) (lookup (List.ofFn x ++ v)) = lookup v :=
    funext (lookup_after_prefix x v)
  rw [hd]
  apply accept_iff_aux
  intro q
  rw [Nat.zero_add, lookup_prefix]

/-- The genuine signed machine value of the guessed block and compiled
profile guard, followed by a deterministic disposal and an arbitrary
continuation on the original wire bank. -/
theorem value_profileAux (copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ) (routes : List Route)
    (env : List ℕ) (ops : List Op) (f : CellMacro.Flags) (v : List Bool) :
    let n := auxSize copies hist.length
    CellMacro.value (List.replicate n .guess ++ (profileGen 0 n copies s w hist routes).expand env ++
      CellMacro.discardBlock n ++ ops) f v =
      if profileValid (lookup v) copies s w hist routes then CellMacro.value ops f v else 0 := by
  let n := auxSize copies hist.length
  apply CellMacro.value_uniqueBlock n (canonicalAux (lookup v) copies hist.length s w)
  intro x tail
  have hc := profileGen_checks 0 n copies s w hist routes env tail f (List.ofFn x ++ v)
  simpa only [n, accept_stack_iff] using hc

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end
