module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0089
public import OAI.Computability.BorderVNP.PlaneProof.S0081
public import OAI.Computability.BorderVNP.PlaneProof.S0019
public import OAI.Computability.BorderVNP.PlaneProof.S0088
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import OAI.Computability.BorderVNP.PlaneProof.S0074
public import OAI.Computability.BorderVNP.PlaneProof.S0050
public import OAI.Computability.BorderVNP.PlaneProof.S0006
public import OAI.Computability.BorderVNP.PlaneProof.S0004
public import OAI.Computability.BorderVNP.PlaneProof.S0067

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenCombiningStep

/-!
# The exact combining operation and its length estimate

Starting with the union of the moved input packs, sort and split its charged
cables into pools, insert all physical histogram networks at once, and sum
over the public profile tuples. The resulting sewn networks satisfy the
first line of (6.3) when the finite motion estimates hold. All old distances
are measured in the quotient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch SeedIntervals
open scoped BigOperators Classical

variable {D m : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A] (e : PaidIdentity K D m) (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool)

/-- The exact refinement into consecutive intervals, before inserting profiles. -/
noncomputable def pieces : Pack D P bits K :=
  ⟨layout p.layout bin perm m, p.layout.bandTables (label p.layout bin perm m) p.table⟩

/-- Public count tuple for the actual matched multiplicities. -/
abbrev Counts := ProfileCounts e (blocks p.layout bin perm m)

/-- Physical output of the combining step indexed by the profile tuple. -/
noncomputable def output (first : Fin D × Bool) (q : Counts e p bin perm) : Pack D P bits K :=
  seedOutput e (blocks p.layout bin perm m) (p := pieces (m := m) p bin perm)
    (partition p.layout bin perm m) (bundle p.layout bin perm m positive) first q

/-- Subdivision and all profile insertions together preserve the full pack tensor. -/
theorem exact_sum (first : Fin D × Bool) (x : Ports bits) :
    p.tensor x = ∑ q : Counts e p bin perm, (output e p bin perm positive first q).tensor x := by
  refine (p.layout.value_bands (label p.layout bin perm m) p.table x).symm.trans ?_
  exact sum_seedOutputs e _ (p := pieces (m := m) p bin perm)
    (partition p.layout bin perm m) (bundle p.layout bin perm m positive) first x

/-- Continue an adaptive profile transcript after the deterministic interval split. -/
noncomputable def history (first : Fin D × Bool) (next : ∀ q : Counts e p bin perm,
    History (output e p bin perm positive first q)) : History p :=
  History.refinePack (q := pieces (m := m) p bin perm)
    (fun x => (p.layout.value_bands (label p.layout bin perm m) p.table x).symm) <|
    .step (combineSeeds e _ (p := pieces (m := m) p bin perm) (partition p.layout bin perm m)
      (bundle p.layout bin perm m positive) first) (fun i => next ((Fintype.equivFin _).symm i))

variable (I : Type*) [Fintype I] (Q : Type*) [PseudoMetricSpace Q]

/-- Public placements of the moved inputs and of the canonical seed crossings.
Only the selected slots of a single seed have to be lifted together. -/
structure Placement where
  /-- Actual quotient sites of all input vertices. -/
  old : p.layout.Site → Q
  /-- A tangent chart for each matched crossing. -/
  chart : A → SeedChart I D
  /-- Projection of each lifted neighborhood back into the quotient host. -/
  project : A → HyperbolicHost I → Q
  /-- Endpoint lifts in this seed's neighborhood. -/
  lift : ∀ a, (layout p.layout bin perm m).CutPorts ((partition p.layout bin perm m).part a) →
    HyperbolicHost I
  /-- Projecting a cable never increases its length. -/
  nonexpanding : ∀ a u v, dist (project a u) (project a v) ≤ dist u v
  /-- Each local lift projects to its own old slot at its actual site. -/
  projects : ∀ a u, project a (lift a u) =
    oldEndpoint (layout p.layout bin perm m) ((partition p.layout bin perm m).part a) old u
  /-- Input bin addresses record the actual common segment length. -/
  bin_length : ∀ c a, bin c = some a → dist (old (p.layout.src c)) (old (p.layout.dst c)) = 2*(chart a).radius
  /-- Direction permutations do not change the length coordinate. -/
  invariant : ∀ i a, (chart (perm i a)).radius = (chart a).radius

variable {I Q}

/-- The quotient charged length of the combined pack before shortening. -/
noncomputable def Placement.input (g : Placement (m := m) p bin perm I Q) : ℝ :=
  chargedLength p.layout g.old (fun c => (bin c).isSome)

/-- The actual quotient charged length of the output associated with the specified counts. -/
noncomputable def Placement.result (g : Placement (m := m) p bin perm I Q) (q : Counts e p bin perm) : ℝ :=
  combinedQuotientLength e _ (pieces (m := m) p bin perm) (partition p.layout bin perm m)
    (bundle p.layout bin perm m positive) g.old (fun c => (bin c.1).isSome) g.project g.chart q

/-- Radius and endpoint tolerance in the common tangent charts. -/
def Placement.fits (g : Placement (m := m) p bin perm I Q) (h ν : ℝ) : Prop :=
  (∀ a, (g.chart a).radius ∈ Set.Icc (0 : ℝ) h) ∧
  ∀ a u, dist (g.lift a u) ((g.chart a).atTerminal ((bundle p.layout bin perm m positive a).terminal u)) ≤
    ν/4 * (g.chart a).radius

/-- Every actual output at a combining step obeys the first inequality of
(6.3). The matched-length saving, pool rounding, preservation of all tensors,
and quotient projection have all been accounted for on the concrete networks.
The two motion hypotheses are the mean coverage and the deviation in (6.2). -/
theorem normalized_length (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ {Q : Type*} [PseudoMetricSpace Q] {P : Type*} {bits : P → ℕ}
      (p : Pack D P bits K) {T B : Type} [Fintype T] [Fintype B]
      (bin : p.layout.Edge → Option (T × B)) (perm : Fin D → Equiv.Perm (T × B))
      (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I Q),
      g.fits p bin perm positive h ν → ∀ copies : ℝ, 0 < copies →
      ∀ (mean : T × B → ℝ) (err : ℝ),
      (g.input p bin perm / copies) / 2 ≤ matchedLength perm (fun a => 2*(g.chart a).radius) mean →
      Real.sqrt (Fintype.card T) *
        Real.sqrt (binEnergy (fun a => (count p.layout bin a : ℝ) / copies - mean a)) ≤ err →
      ∀ q : Counts e p bin perm, g.result e p bin perm positive q / copies ≤
        (1 - (ν/2)/2) * (g.input p bin perm / copies) +
        (ν/2) * ((D : ℝ) * ((2*h) * (Real.sqrt (Fintype.card B) * err))) +
        (ν/2) * ((∑ a, (2*(g.chart a).radius) * (D*m : ℕ)) / copies) := by
  obtain ⟨ν,hν,h,hh,hsave⟩ := quotient_combining_saving (I := I) e
    (Nat.pos_of_ne_zero (NeZero.ne D)) hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro Q _ P bits p T B _ _ bin perm positive g fits copies hk mean err hmean hdev q
  let t := partition p.layout bin perm m
  let b := bundle p.layout bin perm m positive
  let l := fun a : T × B => 2*(g.chart a).radius
  have hl (a : T × B) : 0 ≤ l a ∧ l a ≤ 2*h :=
    ⟨mul_nonneg (by norm_num) (fits.1 a).1, mul_le_mul_of_nonneg_left (fits.1 a).2 (by norm_num)⟩
  have hinv (i : Fin D) (a) : l (perm i a) = l a := by dsimp [l]; rw [g.invariant i a]
  have charged (a) (c) (hc : c ∈ t.part a) : (bin c.1).isSome = true := by
    have he := bin_selected p.layout bin perm m (a := a) ⟨c,hc⟩
    rw [he]; rfl
  have lengths (a) (c : ↥(t.part a)) : dist (g.old (p.layout.src c.val.1)) (g.old (p.layout.dst c.val.1)) =
      2*(g.chart a).radius := (g.bin_length _ _ (bin_selected p.layout bin perm m c)).trans (hinv _ _)
  have raw := hsave (pieces (m := m) p bin perm) t _ b g.old (fun c => (bin c.1).isSome)
    g.project g.chart g.lift g.nonexpanding g.projects fits.1 charged lengths fits.2 q
  have hsel := (t.selectedLength_sum g.old).symm.trans
    (SeedIntervals.selectedLength_eq p.layout bin perm m g.old l g.bin_length hinv)
  have hraw : g.result e p bin perm positive q ≤ g.input p bin perm - (ν/2) *
      (∑ a, l a * pooledBits m (fun d => count p.layout bin (perm d a))) := by
    exact raw.trans_eq (congrArg₂ (fun x y : ℝ => x - (ν/2)*y)
      (p.layout.chargedLength_bands (label p.layout bin perm m) g.old (fun c => (bin c).isSome)) hsel)
  have hdiv := div_le_div_of_nonneg_right hraw hk.le
  rw [sub_div, mul_div_assoc] at hdiv
  simpa only [Fintype.card_fin] using normalized_length_saving perm l hl (by positivity) hinv
    (count p.layout bin) mean hk (show 0 ≤ ν/2 by positivity) hm hmean hdev hdiv

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochSewnConcentration

/-!
# Concentration of the actual sewn profile

After normalizing by the input multiplicity, the count of every output
tile satisfies the bounded-neighbor estimate with one fixed expansion
constant. Equation (6.2) then gives the concentration part of (6.3)
for the joint histogram's real physical pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Epoch Crossing Finset
open scoped Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {T B : Type} [Fintype T] [Fintype B]

/-- The second estimate in (6.3) with the left-hand side computed from
the eligible physical edges of the concrete simultaneous profile replacement.
Eligibility can select precisely the positive-length charged segments whose
midpoint lies in the given output tile. -/
theorem sewnProfile_concentration (e : PaidIdentity K D m) (j : T × B → ℕ)
    {p : Pack D P bits K} (t : AddressPartition p.layout (T × B))
    (b : ∀ a, Bundle p.layout (t.part a) (j a*m)) (q : ProfileCounts e j)
    (active : p.layout.Edge → Prop) (addr : p.layout.Edge → T × B) (donor : Equiv.Perm (T × B))
    (near : T → Finset (T × B)) (post : T → (sewnProfile e j t b q).Edge → Prop)
    (hretain : ∀ o (x : {x : p.layout.Edge // x ∉ t.selected}), post o (.inr (.inl x)) →
      active x.val ∧ addr x.val ∈ near o)
    (hhook : ∀ o a k, post o (.inl (t.includePort a k)) → donor a ∈ near o)
    (hnew : ∀ o a x, post o (.inr (.inr ⟨a,x⟩)) → donor a ∈ near o)
    (hwidth : ∀ a, j a ≤ addressWidth p.layout.width active addr (donor a))
    (fanIn fanOut : ℕ) (hIn : ∀ o, (near o).card ≤ fanIn)
    (hOut : ∀ a, (univ.filter fun o => a ∈ near o).card ≤ fanOut)
    (g : T × B → ℝ) {k W err : ℝ} (hk : 0 < k)
    (hmean : Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy g) ≤ W)
    (hdev : Real.sqrt (Fintype.card T) * Real.sqrt
      (binEnergy fun a => addressWidth p.layout.width active addr a / k - g a) ≤ err) :
    Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy (fun o =>
      testedWidth (sewnProfile e j t b q).width (post o) / k)) ≤
      ((1 + profileWidthBound e : ℕ) : ℝ) * Real.sqrt ((fanIn : ℝ) * fanOut) * (W + err) := by
  let G : ℝ := (1 + profileWidthBound e : ℕ)
  let s (a : T × B) : ℝ := addressWidth p.layout.width active addr a / k
  let x (o : T) : ℝ := testedWidth (sewnProfile e j t b q).width (post o) / k
  have hG : 0 < G := by dsimp [G]; positivity
  have hx (o : T) : 0 ≤ x o / G := by dsimp [x]; positivity
  have hload (o : T) : x o / G ≤ ∑ a ∈ near o, s a := by
    have h := sewnProfile_width_le e j t b q active addr donor (near o) (post o)
      (hretain o) (hhook o) (hnew o) hwidth
    have hcast : (testedWidth (sewnProfile e j t b q).width (post o) : ℝ) ≤
        G * ∑ a ∈ near o, (addressWidth p.layout.width active addr a : ℝ) := by
      dsimp only [G]
      exact_mod_cast h
    rw [div_le_iff₀ hG]
    dsimp only [x,s]
    rw [← Finset.sum_div]
    calc
      _ ≤ (G * ∑ a ∈ near o, (addressWidth p.layout.width active addr a : ℝ)) / k :=
        div_le_div_of_nonneg_right hcast hk.le
      _ = _ := by ring
  have h := normalized_concentration near s g (fun o => x o / G) fanIn fanOut
    hx hload hIn hOut hmean hdev
  have henergy : binEnergy (fun o => x o / G) = binEnergy x / G^2 := by
    simp only [binEnergy, div_pow, Finset.sum_div]
  have hsqrt : Real.sqrt (binEnergy (fun o => x o / G)) = Real.sqrt (binEnergy x) / G := by
    rw [henergy,Real.sqrt_div (show 0 ≤ binEnergy x from sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq hG.le]
  rw [hsqrt, ← mul_div_assoc, div_le_iff₀ hG] at h
  change Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy x) ≤ G * _ * _
  calc
    _ ≤ (Real.sqrt ((fanIn : ℝ) * fanOut) * (W+err)) * G := h
    _ = _ := by ring

end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverFramePositionLaw

/-! # Normalized hyperbolic area on an exact position tile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Matrix Set UpperHalfPlane
open scoped ENNReal NNReal

/-- The real special linear group preserves the hyperbolic area density `dx dy / y²`. -/
theorem measurePreserving_plane_action (g : SL) :
    MeasurePreserving (fun z : ℍ => g • z) volume volume :=
  measurePreserving_smul (g : GL (Fin 2) ℝ) volume

/-- Hyperbolic area is strictly positive on nonempty open subsets of the half plane. -/
instance planeVolume_openPos : (volume : Measure ℍ).IsOpenPosMeasure := by
  constructor
  intro U hU hn hzero
  rw [UpperHalfPlane.volume_def] at hzero
  let w (z : ℍ) : ℝ≥0∞ := ↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2)
  have hw : Measurable w := by unfold w; fun_prop
  have hp (z : ℍ) : w z ≠ 0 := by
    have h : (NNReal.mk z.im z.im_pos.le) ≠ 0 := fun e => z.im_ne_zero (congrArg NNReal.toReal e)
    exact ENNReal.coe_ne_zero.mpr (pow_ne_zero _ (div_ne_zero one_ne_zero h))
  have hc := (withDensity_absolutelyContinuous' hw.aemeasurable (Filter.Eventually.of_forall hp)) hzero
  rw [Measure.comap_apply _ UpperHalfPlane.measurableEmbedding_coe.injective
    (fun _ => UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr) _ hU.measurableSet] at hc
  exact (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hU).measure_ne_zero volume (hn.image _) hc

/-- The canonical position tile has finite hyperbolic area. -/
theorem planeTile_volume_ne_top (l : ℕ) : (volume : Measure ℍ) (planeTile l) ≠ ∞ :=
  ((measure_mono (show planeTile l ⊆ dirichlet (l+1) from fun _ h => h.1)).trans_lt
    (dirichlet_compact (l+1)).measure_lt_top).ne

/-- The countably many translates of the position tile cover the upper half plane, hence
its hyperbolic area is positive. -/
theorem planeTile_volume_ne_zero (l : ℕ) : (volume : Measure ℍ) (planeTile l) ≠ 0 := by
  intro hzero
  let A (u : gamma (l+1)) := (fun z : ℍ => gammaSL (l+1) u • z) ⁻¹' planeTile l
  have h : ⋃ u, A u = Set.univ := by
    apply eq_univ_iff_forall.mpr
    intro z
    obtain ⟨u,hu,_⟩ := existsUnique_mem_planeTile l z
    exact mem_iUnion.mpr ⟨u,hu⟩
  apply isOpen_univ.measure_ne_zero (volume : Measure ℍ) univ_nonempty
  rw [← h]
  apply measure_iUnion_null
  intro u
  exact ((measurePreserving_plane_action (gammaSL (l+1) u)).measure_preimage
    (planeTile_measurable l).nullMeasurableSet).trans hzero

/-- The position coordinate of a uniformly sampled frame in the chosen base tile. -/
noncomputable def positionLaw (l : ℕ) : Measure ℍ :=
  ((volume : Measure ℍ) (planeTile l))⁻¹ • volume.restrict (planeTile l)

instance positionLaw_probability (l : ℕ) : IsProbabilityMeasure (positionLaw l) := by
  constructor
  simp only [positionLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (planeTile_volume_ne_zero l) (planeTile_volume_ne_top l)

/-- The reciprocal tile area dominates the normalized position density everywhere. -/
theorem positionLaw_le (l : ℕ) :
    positionLaw l ≤ ((volume : Measure ℍ) (planeTile l))⁻¹ • volume := by
  intro S
  change ((volume : Measure ℍ) (planeTile l))⁻¹ * volume.restrict (planeTile l) S ≤
    ((volume : Measure ℍ) (planeTile l))⁻¹ * volume S
  gcongr
  exact Measure.restrict_le_self

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicPopulation

/-! # Counting moved cable widths from sparse public rows

The physical row name stays fixed while its charge bit, width and moved bin are
inputs. A row contributes once even if the cable's slots are shared by several
local computations. An unused row or uncharged cable contributes zero regardless
of its address and payload. One query is made for each legal bin, including empty
bins. No query or source row is allocated for each individual cable bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Crossing ParseBatchSort PackedHistogram VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin
open scoped BigOperators

variable {U σ : Type*} {A : Type} {k w : ℕ}

/-- Pin selection from a preceding moved-row frame. Distinct fields may share wires. -/
structure Pins (U σ : Type*) (k w : ℕ) where
  /-- Set only on an occupied, charged row. -/
  active : U → σ
  /-- Numerical address of the moved bin. -/
  key : U → Fin k → σ
  /-- Binary cable width. -/
  width : U → Fin w → σ

variable (p : Pins U σ k w)

private def weight (u : U) (j : Fin w) : Expr σ :=
  .and (.input (p.active u)) (.input (p.width u j))

private theorem zeroValue : ∀ v, value (fun _ : Fin v => false) = 0
  | 0 => rfl
  | v+1 => by simp [value, zeroValue v]

private theorem weight_value (x : σ → Bool) (u : U) :
    wordValue x (weight p u) = if x (p.active u) then value (x ∘ p.width u) else 0 := by
  cases h : x (p.active u) <;> simp [weight,wordValue,StatementCircuit.Expr.eval,h,
    Function.comp_def,zeroValue]

variable [Fintype U] [Fintype A] [Fintype σ]

/-- One sparse batch of additions. Source and query rows are padded jointly. -/
noncomputable def frame (code : A ↪ Fin (2^k)) : Frame σ (A × Fin w) :=
  queries (layout U A) (fun u j => .input (p.key u j)) (weight p) (fun a => fixed (code a))

/-- Gate bound per padded lane in the two sorts and segmented addition. -/
def laneCost (b k w : ℕ) : ℕ :=
  (k+1+w)*3 + ((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) +
    w*(60*k+16*w+33) + b^2*(24*(w+b)+1)

/-- The sorting width is logarithmic in the number of real rows and legal bins.
Only the linear prefactor depends directly on that row count. -/
theorem frame_size (code : A ↪ Fin (2^k)) :
    let n := Fintype.card U + Fintype.card A
    (frame p code).size ≤ 2*(n+1)*laneCost (Nat.clog 2 n) k w := by
  intro n
  have pad : 2^(Nat.clog 2 n) ≤ 2*(n+1) := by
    by_cases hn : n = 0
    · simp [hn]
    · have := layout_size U A (Nat.pos_of_ne_zero hn)
      change 2^(Nat.clog 2 n) < 2*n at this
      omega
  exact (queries_size (layout U A) (fun u j => .input (p.key u j)) (weight p)
    (fun a => fixed (code a)) 3 (by decide) (fun _ _ => by change 1 ≤ 3; decide)
    (fun _ _ => le_rfl) (fun _ _ => by change 1 ≤ 3; decide)).trans (Nat.mul_le_mul_right _ pad)

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option A)
    (slot : N.Edge ↪ U) (code : A ↪ Fin (2^k)) (x : σ → Bool)

omit [Fintype U] [Fintype A] [Fintype σ] in
/-- The relation between the physical moved rows and the mathematical network.
Only a live row has to hold a legal address or a correct width. -/
structure Represents : Prop where
  /-- Exactly the edges assigned a bin are active in their reserved row. -/
  active : ∀ e, x (p.active (slot e)) = (bin e).isSome
  /-- The remaining reserved row names are inactive. -/
  absent : ∀ u, u ∉ Set.range slot → x (p.active u) = false
  /-- The numerical address names the bin of the moved cable. -/
  address : ∀ e a, bin e = some a → value (x ∘ p.key (slot e)) = (code a).val
  /-- The active cable's word gives its full width. -/
  width : ∀ e a, bin e = some a → value (x ∘ p.width (slot e)) = N.width e

omit [Fintype A] [Fintype σ] in
private theorem bucket_eq (h : Represents p N bin slot code x) (t : ℕ) :
    (∑ u, if wordValue x (fun j => .input (p.key u j)) = t then wordValue x (weight p u) else 0) =
      ∑ e, if (bin e).any (fun a => decide ((code a).val = t)) then N.width e else 0 := by
  classical
  let g (u : U) := if wordValue x (fun j => .input (p.key u j)) = t then wordValue x (weight p u) else 0
  change ∑ u, g u = _
  rw [← Finset.sum_subset (s₁ := Finset.univ.map slot) (s₂ := Finset.univ)
    (Finset.subset_univ _) (f := g) (by
      intro u _ hu
      have hr : u ∉ Set.range slot := by simpa using hu
      simp [g, weight_value, h.absent u hr])]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro e _
  cases hb : bin e with
  | none => simp [g,weight_value,h.active,hb]
  | some a =>
    have hk : wordValue x (fun j => .input (p.key (slot e) j)) = (code a).val := h.address e a hb
    simp [g,weight_value,h.active,hb,hk,h.width e a hb]

/-- Every output word equals the bin's integral population in the interval allocator.
The word-fit hypothesis only concerns legal bins. It permits unused numerical keys
and arbitrary stale data at every inactive slot. -/
theorem frame_count (h : Represents p N bin slot code x)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : A) :
    value (fun j => (frame p code).eval x (a,j)) = SeedIntervals.count N bin a := by
  classical
  let ks (u : U) (j : Fin k) : Expr σ := .input (p.key u j)
  have atCode (b : A) :
      (∑ u, if wordValue x (ks u) = (code b).val then wordValue x (weight p u) else 0) =
        SeedIntervals.count N bin b := by
    rw [SeedIntervals.count_eq_sum, bucket_eq p N bin slot code x h]
    apply Finset.sum_congr rfl
    intro e _
    cases he : bin e <;> simp [Fin.val_inj, code.injective.eq_iff]
  have hf (t : ℕ) : (∑ u, if wordValue x (ks u) = t then wordValue x (weight p u) else 0) < 2^w := by
    by_cases ht : ∃ b, (code b).val = t
    · obtain ⟨b,rfl⟩ := ht
      exact (atCode b).trans_lt (fits b)
    · rw [bucket_eq p N bin slot code x h]
      have hz (e : N.Edge) : (bin e).any (fun a => decide ((code a).val = t)) = false := by
        cases bin e with
        | none => rfl
        | some a => simp [show (code a).val ≠ t from fun eq => ht ⟨a,eq⟩]
      simp [hz]
  rw [frame, queries_value _ _ _ _ _ hf, fixed_value]
  exact atCode a

/-- One expanded-size bound supplies all required per-bin word capacities. -/
theorem frame_count_of_total (h : Represents p N bin slot code x)
    (fits : (∑ e, N.width e) < 2^w) (a : A) :
    value (fun j => (frame p code).eval x (a,j)) = SeedIntervals.count N bin a := by
  classical
  apply frame_count p N bin slot code x h _ a
  intro b
  rw [SeedIntervals.count_eq_sum]
  apply lt_of_le_of_lt _ fits
  exact Finset.sum_le_sum fun _ _ => by split <;> omega

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenSeedDescriptorFrozen

/-!
# Uncharged cable rows

A cable outside the matching bins travels intact in its tail. All its
other reserved band rows are empty. The stable serializer therefore uses the
original width and local bit ordinal, independent of the size of the word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing Packing
open scoped Classical

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- Frozen cable record: the tail spans the old width and all direction pieces have width zero. -/
noncomputable def frozenDescriptor (unusedBin : ℕ) (e : N.Edge) (b : Band D) : CutDescriptor :=
  ⟨cableName N e, unusedBin, 0, N.width e, 0, if b.isNone then N.width e else 0⟩

private theorem frozen_label (e : N.Edge) (he : bin e = none) (k : Fin (N.width e)) :
    label N bin perm m e k = none := by
  unfold label
  split
  · rfl
  · rename_i c hc
    cases he.symm.trans hc

private noncomputable def frozenOrder (e : N.Edge) (he : bin e = none) :
    Fin (N.width e) ≃o N.BandBits (label N bin perm m) e none where
  toFun k := ⟨k, frozen_label N bin perm m e he k⟩
  invFun k := k.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private theorem frozen_tail (e : N.Edge) (he : bin e = none) :
    (layout N bin perm m).width (e,none) = N.width e := by
  let E := (N.bandOrder (label N bin perm m) e none).toEquiv.trans (frozenOrder N bin perm m e he).symm.toEquiv
  simpa only [Fintype.card_fin] using Fintype.card_congr E

/-- Frozen width records agree with every actual reserved row, including empty direction rows. -/
theorem frozen_width (unusedBin : ℕ) (e : N.Edge) (he : bin e = none) (b : Band D) :
    (layout N bin perm m).width (e,b) = (frozenDescriptor N unusedBin e b).span := by
  cases b with
  | none => simpa [frozenDescriptor, CutDescriptor.span, overlapWidth, cutOffset] using frozen_tail N bin perm m e he
  | some z =>
    simp only [frozenDescriptor, Option.isNone_some, Bool.false_eq_true, ite_false, CutDescriptor.span,
      overlapWidth, cutOffset, Nat.min_zero, Nat.sub_self]
    by_contra hn
    let k : Fin ((layout N bin perm m).width (e,some z)) := ⟨0,Nat.pos_of_ne_zero hn⟩
    let u := N.bandOrder (label N bin perm m) e (some z) k
    cases (frozen_label N bin perm m e he u.val).symm.trans u.property

/-- The frozen tail reads the identical ordinal of the old cable. -/
theorem frozen_oldBit (e : N.Edge) (he : bin e = none) (k : Fin ((layout N bin perm m).width (e,none))) :
    (N.bandOrder (label N bin perm m) e none k).val.val = k.val := by
  let alt := (Fin.castOrderIso (frozen_tail N bin perm m e he)).trans (frozenOrder N bin perm m e he)
  exact congrArg (fun f : Fin ((layout N bin perm m).width (e,none)) ≃o
    N.BandBits (label N bin perm m) e none => (f k).val.val)
    (Subsingleton.elim (N.bandOrder (label N bin perm m) e none) alt)

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCutCircuit

/-! # Boolean execution of the public interval split

Each sorted cable row and each constant-numbered pool determines a cut descriptor. The Boolean
circuit here produces the actual old bit offset, selected width and new terminal offset of the
network in `ShortenSeedDescriptor`. All rows share the previous sorting and prefix-scan gates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CutCircuit

open VPVNP.VerifierNetwork Word ParseBatchSort Shortening.SeedIntervals

/-- Four word operands after the sorting and bin-prefix scans. -/
inductive Input where | start | width | lo | hi
  deriving DecidableEq

instance : Fintype Input :=
  ⟨{.start, .width, .lo, .hi}, by intro i; cases i <;> simp⟩

/-- Three quantities needed at each endpoint when writing the sparse terminal plan. -/
inductive Result where | start | span | ordinal
  deriving DecidableEq

instance : Fintype Result :=
  ⟨{.start, .span, .ordinal}, by intro i; cases i <;> simp⟩

/-- Public input words of the actual split-network descriptor. -/
def Input.read (d : CutDescriptor) : Input → ℕ
  | .start => d.start | .width => d.width | .lo => d.lo | .hi => d.hi

/-- The actual start, width and terminal ordinal used by the chosen band. -/
def Result.read (d : CutDescriptor) : Result → ℕ
  | .start => d.localStart | .span => d.span | .ordinal => d.ordinal

private def offset (side : Input) : WidthExpr Input :=
  .binary .minimum (.field .width) (.binary .sub (.field side) (.field .start))

private def expression : Result → WidthExpr Input
  | .start => offset .lo
  | .span => .binary .sub (offset .hi) (offset .lo)
  | .ordinal => .binary .sub (.binary .add (.field .start) (offset .lo)) (.field .lo)

private theorem exact_eval (d : CutDescriptor) (r : Result) :
    (expression r).eval (Input.read d) = r.read d := by cases r <;> rfl

private theorem safe {d : CutDescriptor} {w : ℕ} (hroom : d.start + d.width < 2^w)
    (hlo : d.lo < 2^w) (hhi : d.hi < 2^w) (r : Result) :
    (expression r).Fits w (Input.read d) := by
  cases r <;> simp only [expression, offset, WidthExpr.Fits, WidthExpr.eval, Op.apply, Input.read] <;> omega

private theorem nodes (r : Result) : (expression r).nodes ≤ 11 := by cases r <;> decide

/-- Actual batched descriptor circuit. Sorting and group prefix computation can be spliced
once as `source`, independently of the number of bands read. -/
theorem exists_local_cutFrame {σ Row : Type*} [Fintype σ] [Fintype Row] (w : ℕ)
    (source : Frame σ (Row × Input × Fin w)) :
    ∃ out : Frame σ (Row × Result × Fin w),
      out.size ≤ source.size + 1 + Fintype.card Row * (3300 * (w+1)^2) ∧
      ∀ (x : σ → Bool) (i : Row) (d : CutDescriptor),
        (∀ f, value (fun j => source.eval x (i,f,j)) = f.read d) →
        d.start + d.width < 2^w → d.lo < 2^w → d.hi < 2^w →
        ∀ r, value (fun j => out.eval x (i,r,j)) = r.read d := by
  classical
  let leaf (i : Row × Result) : Frame (Row × Input × Fin w) (Fin w) :=
    ((expression i.2).frame w).subst (Frame.initial (fun f => (i.1,f)))
  obtain ⟨joint, hj, he⟩ := Crossing.exists_parallelFrames leaf
  let names (z : Row × Result × Fin w) : Σ _ : Row × Result, Fin w := ⟨(z.1,z.2.1),z.2.2⟩
  refine ⟨(joint.select names).subst source, ?_, ?_⟩
  · have hl (i : Row × Result) : (leaf i).size ≤ 1100 * (w+1)^2 := by
      simp only [leaf, Frame.subst_size, Frame.initial_size, zero_add]
      exact ((expression i.2).frame_size w).trans (by
        have hn := Nat.mul_le_mul_right (100 * (w+1)^2) (nodes i.2)
        simpa only [← Nat.mul_assoc] using hn)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
    have hcard : Fintype.card Result = 3 := by decide
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, hcard, nsmul_eq_mul] at hsum
    rw [Frame.subst_size, Frame.select_size]
    calc
      _ ≤ source.size + (1 + (Fintype.card Row * 3) * (1100 * (w+1)^2)) :=
        Nat.add_le_add_left (hj.trans (Nat.add_le_add_left hsum 1)) _
      _ = _ := by ring
  · intro x i d hinput hroom hlo hhi r
    let z := fun p : Input × Fin w => source.eval x (i,p)
    have hzin : (fun f => value (fun j => z (f,j))) = Input.read d := funext hinput
    have hfit : (expression r).Fits w (fun f => value (fun j => z (f,j))) := by
      rw [hzin]
      exact safe hroom hlo hhi r
    calc
      _ = value (fun j => ((expression r).frame w).eval z j) := by
        apply congrArg value
        funext j
        simp only [Frame.subst_eval, Frame.select_eval, names, he, leaf]
        congr 1
        funext p
        simp [z]
      _ = (expression r).eval (fun f => value (fun j => z (f,j))) :=
        (expression r).frame_value w z hfit
      _ = r.read d := by rw [hzin, exact_eval]

/-- Actual batched descriptor circuit. Sorting and group prefix computation can be spliced
once as `source`, independently of the number of bands read. -/
theorem exists_cutFrame {σ Row : Type*} [Fintype σ] [Fintype Row] (w : ℕ)
    (source : Frame σ (Row × Input × Fin w)) :
    ∃ out : Frame σ (Row × Result × Fin w),
      out.size ≤ source.size + 1 + Fintype.card Row * (3300 * (w+1)^2) ∧
      ∀ (x : σ → Bool) (d : Row → CutDescriptor),
        (∀ i f, value (fun j => source.eval x (i,f,j)) = f.read (d i)) →
        (∀ i, (d i).start + (d i).width < 2^w ∧ (d i).lo < 2^w ∧ (d i).hi < 2^w) →
        ∀ i r, value (fun j => out.eval x (i,r,j)) = r.read (d i) := by
  obtain ⟨f,hf,he⟩ := exists_local_cutFrame w source
  exact ⟨f,hf,fun x d h fit i => he x i (d i) (h i) (fit i).1 (fit i).2.1 (fit i).2.2⟩

end Packing.CutCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenSeedDescriptorPorts

/-!
# Wiring the compressed interval descriptors into sparse cells

A slice advances only the lane base of the original port. The copy and lane
strides may be arbitrary. Every matched interval is represented by a single
repeated equality record between its old-cable and crossing-terminal slices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing CellSparse

namespace CutDescriptor

/-- Advance a port by an offset in lanes; its two strides are preserved. -/
def slice (p : Port) (offset : ℕ) : Port :=
  ⟨p.base + offset * p.laneStride, p.copyStride, p.laneStride⟩

/-- Looking up a lane in a shifted port adds the offset to its original lane index. -/
theorem slice_atBit (p : Port) (offset copy lane : ℕ) :
    (slice p offset).atBit copy lane = p.atBit copy (offset + lane) := by
  unfold slice Port.atBit
  ring

/-- The slice on the old cable, in original bit order. -/
def oldPort (d : CutDescriptor) (p : Port) := slice p d.localStart

/-- The slice on the crossing terminal, in common matched-prefix order. -/
def terminalPort (d : CutDescriptor) (p : Port) := slice p d.ordinal

/-- One sparse concatenation record for all retained lanes across all copies. -/
def concatRow (d : CutDescriptor) (copies : ℕ) (old terminal : Port) : Record :=
  .equal copies d.span (d.oldPort old) (d.terminalPort terminal)

end CutDescriptor

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ)

/-- The source address of the sparse equality is the old allocation's physical bit address. -/
theorem oldPort_atBit {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D)
    (old : Port) (copy : ℕ) (k : Fin ((layout N bin perm m).width (e.val,b))) :
    ((descriptor N bin perm m binName e b).oldPort old).atBit copy k.val =
      old.atBit copy (N.bandOrder (label N bin perm m) e.val b k).val.val := by
  rw [bandOrder_eq_oldBit N bin perm m binName]
  exact CutDescriptor.slice_atBit old _ _ _

/-- The destination address is the bundle's original, public matched ordinal in every copy. -/
theorem terminalPort_atBit (positive : N.Edge → Bool) (a : A) (d : Fin D)
    (e : {e : N.Edge // bin e = some (perm d a)}) (terminal : Port) (copy : ℕ)
    (k : Fin ((layout N bin perm m).width (e.val,some (d,true)))) :
    ((descriptor N bin perm m binName e (some (d,true))).terminalPort terminal).atBit copy k.val =
      terminal.atBit copy ((bundle N bin perm m positive a).order d ⟨prefixEdge N bin perm m a d e,k⟩).val := by
  rw [bundle_order_eq_terminalBit N bin perm m binName]
  exact CutDescriptor.slice_atBit terminal _ _ _

/-- Equality of the sparse slices checks exactly the original cable-to-terminal concatenation
at both endpoint orientations, including empty intervals and zero copies. -/
theorem concatRow_iff (positive : N.Edge → Bool) (a : A) (d : Fin D)
    (e : {e : N.Edge // bin e = some (perm d a)}) (old terminal : Port) (copies : ℕ)
    (bank : ℕ → Bool) :
    let desc := descriptor N bin perm m binName e (some (d,true))
    (∀ copy < copies, ∀ i < desc.span,
      bank ((desc.oldPort old).atBit copy i) = bank ((desc.terminalPort terminal).atBit copy i)) ↔
      ∀ copy < copies, ∀ k : Fin ((layout N bin perm m).width (e.val,some (d,true))),
        bank (old.atBit copy (N.bandOrder (label N bin perm m) e.val (some (d,true)) k).val.val) =
          bank (terminal.atBit copy
            ((bundle N bin perm m positive a).order d ⟨prefixEdge N bin perm m a d e,k⟩).val) := by
  dsimp only
  let hw := descriptor_width N bin perm m binName e (some (d,true))
  constructor
  · intro h copy hc k
    rw [← oldPort_atBit N bin perm m binName e (some (d,true)),
      ← terminalPort_atBit N bin perm m binName positive a d e]
    exact h copy hc k.val (k.isLt.trans_eq hw)
  · intro h copy hc i hi
    let k : Fin ((layout N bin perm m).width (e.val,some (d,true))) := ⟨i, hi.trans_eq hw.symm⟩
    exact (congrArg bank (oldPort_atBit N bin perm m binName e (some (d,true)) old copy k)).trans
      ((h copy hc k).trans (congrArg bank (terminalPort_atBit N bin perm m binName positive a d e terminal copy k)).symm)

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistogramDeck

/-! # Circuit realizations of the deck fiber histograms

One hardwired query per residue reads its entire dynamic bin. Signed entries
are represented as the difference of two nonnegative channels.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchSort VPVNP.VerifierNetwork

variable {G H P σ : Type*} [Fintype G] [Fintype H] [Fintype P] [Fintype σ] [DecidableEq H]
variable {b k w : ℕ}

/-- Hardwire one marker per residue and sum every source row in its bucket. -/
noncomputable def deck (e : Fin (2^b) ≃ Rows G H P) (index : H ↪ Fin (2^k))
    (keys : G → Fin k → Expr σ) (entries : G → Fin w → Expr σ) : Frame σ (H × Fin w) :=
  queries e keys entries (fun c => fixed (index c))

/-- Per-residue integer bounds suffice for the bit circuit, including dynamically computed bins. -/
theorem deck_value (e : Fin (2^b) ≃ Rows G H P) (index : H ↪ Fin (2^k))
    (keys : G → Fin k → Expr σ) (entries : G → Fin w → Expr σ) (x : σ → Bool) (π : G → H)
    (hkey : ∀ u, wordValue x (keys u) = (index (π u)).val)
    (fits : ∀ h, CoverDeck.histogram π (fun u => wordValue x (entries u)) h < 2^w) (c : H) :
    value (fun j => (deck e index keys entries).eval x (c,j)) =
      CoverDeck.histogram π (fun u => wordValue x (entries u)) c := by
  classical
  have eq (h : H) : (∑ u, if wordValue x (keys u) = (index h).val then wordValue x (entries u) else 0) =
      CoverDeck.histogram π (fun u => wordValue x (entries u)) h := by
    simp [CoverDeck.histogram, CoverDeck.fiber, Finset.sum_filter, hkey, Fin.val_inj, index.injective.eq_iff]
  have hf (a : ℕ) : (∑ u, if wordValue x (keys u) = a then wordValue x (entries u) else 0) < 2^w := by
    by_cases ha : ∃ h, (index h).val = a
    · obtain ⟨h,rfl⟩ := ha
      exact (eq h).trans_lt (fits h)
    · have hn (u) : wordValue x (keys u) ≠ a := fun he => ha ⟨π u, (hkey u).symm.trans he⟩
      simp [hn]
  rw [deck, queries_value _ _ _ _ _ hf, fixed_value, eq]

/-- The difference of the two computed channels gives the signed integer histogram in §5.3. -/
theorem deck_signed (e : Fin (2^b) ≃ Rows G H P) (index : H ↪ Fin (2^k))
    (keys : G → Fin k → Expr σ) (positive negative : G → Fin w → Expr σ) (x : σ → Bool)
    (π : G → H) (entry : G → ℤ) (hkey : ∀ u, wordValue x (keys u) = (index (π u)).val)
    (hentry : ∀ u, (wordValue x (positive u) : ℤ) - wordValue x (negative u) = entry u)
    (hp : ∀ h, CoverDeck.histogram π (fun u => wordValue x (positive u)) h < 2^w)
    (hn : ∀ h, CoverDeck.histogram π (fun u => wordValue x (negative u)) h < 2^w) (c : H) :
    (value (fun j => (deck e index keys positive).eval x (c,j)) : ℤ) -
      value (fun j => (deck e index keys negative).eval x (c,j)) = CoverDeck.histogram π entry c := by
  rw [deck_value e index keys positive x π hkey hp, deck_value e index keys negative x π hkey hn]
  simp only [CoverDeck.histogram, Nat.cast_sum, ← Finset.sum_sub_distrib, hentry]

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryTensor

/-! # Replacing the dependent tensor-history sum by the checked Boolean profile bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive VPVNP.VerifierNetwork
open scoped Classical

variable {k b : ℕ} {A : ℕ → Type*} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)] {S : System k b A}
variable {σ R : Type*} [Fintype σ]

/-- Summing over all static profile bit strings with invalid strings contributing zero reproduces
the exact dependent sum, preserving multiplicity of equal output states. -/
theorem sum_transcripts [AddCommMonoid R] (C : Codec S G) (rep : Represents A W) (step : Steps k b W G)
    (correct : LocalCorrect C rep step) (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (fs : Leaves k (Frame σ (W 0)) n) (x : σ → Bool) (hl : LeafState rep x n a fs)
    (readout : (W n → Bool) → R) (value : A n → R) (hr : ∀ z s, rep n z s → readout z = value s) :
    (∑ g : Slot k G n → Bool, if flag step n hn fs x g then readout (output step n hn fs x g) else 0) =
      ∑ q : (S.histories n hn a).Index, value (state n hn a q) := by
  classical
  let acc := fun g : Slot k G n → Bool => flag step n hn fs x g = true
  let y := fun g : Slot k G n → Bool => readout (output step n hn fs x g)
  change (∑ g : Slot k G n → Bool, if acc g then y g else 0) = _
  have sumA : (∑ g : Slot k G n → Bool, if acc g then y g else 0) = ∑ z : {g // acc g}, y z.val := by
    rw [← Finset.sum_filter, Finset.sum_subtype (p := acc) _ (fun _ => by simp) y]
  rw [sumA, ← (acceptedEquiv C rep step correct n hn a fs x hl).sum_comp]
  apply Finset.sum_congr rfl
  intro q _
  change readout (output step n hn fs x (encode C n hn a q)) = _
  exact hr _ _ ((semantics C rep step correct n hn a fs x hl _).2 q rfl)

variable {D : ℕ} {P : Type} {bits : P → ℕ}

/-- Exact physical contraction after replacing every dependent profile choice by the public
static bits accepted by the compiled Boolean history verifier. -/
theorem tensor_transcripts [CommSemiring R] (C : Codec S G) (rep : Represents A W) (step : Steps k b W G)
    (correct : LocalCorrect C rep step) (pack : ∀ j, A j → Shortening.Pack D (Port k P j) (width bits k j) R)
    (exact : S.Exact pack) (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (fs : Leaves k (Frame σ (W 0)) n) (x : σ → Bool) (hl : LeafState rep x n a fs)
    (ports : Crossing.Ports (width bits k n)) (readout : (W n → Bool) → R)
    (hr : ∀ z s, rep n z s → readout z = (pack n s).tensor ports) :
    (parallelLeaves (pack 0) n a).tensor ports =
      ∑ g : Slot k G n → Bool, if flag step n hn fs x g then readout (output step n hn fs x g) else 0 := by
  rw [sum_transcripts C rep step correct n hn a fs x hl readout _ hr]
  exact S.tensor_histories pack exact n hn a ports

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryEpoch

/-! # An inner shortening tree as the next outer epoch's local profile circuit

The epoch reads the flat, ordered K^b child states and the disjoint local slots
of its b internal shortening rounds. Its output frame can be used directly
as a local transform in the outer history traversal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork

variable {k b : ℕ} {A : ℕ → Type*} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)] {S : System k b A}

/-- Relabel the genuine inner dependent sum by its final physical state. -/
def flatChoice (S : System k b A) (c : Fin (k^b) → A 0) : ProfileSum (A b) :=
  let a := leavesEquiv k (A 0) b c
  ⟨(S.histories b le_rfl a).Index, inferInstance, state b le_rfl a⟩

/-- The local word of an outer epoch is exactly its full inner profile bit tree. -/
def flatWord (C : Codec S G) (c : Fin (k^b) → A 0) (q : (flatChoice S c).Index) : Slot k G b → Bool :=
  encode C b le_rfl (leavesEquiv k (A 0) b c) q

omit [∀ j, Fintype (G j)] in
theorem flatWord_injective (C : Codec S G) (c : Fin (k^b) → A 0) : Function.Injective (flatWord C c) :=
  encode_injective C b le_rfl _

private noncomputable def leafFrames (k b : ℕ) (T : Type) [Fintype T] :=
  leavesEquiv k (Frame (Fin (k^b) × T) T) b (fun i => Frame.initial fun j => (i,j))

/-- A full inner traversal as a single physical epoch frame on its row-major child state wires. -/
noncomputable def flatEpoch (step : Steps k b W G) :
    Frame (LocalPins (k^b) (W 0) (Slot k G b)) (Result (W b)) :=
  compile step b le_rfl (leafFrames k b (W 0))

private theorem every_flat {T : Type*} (test : T → Prop) (n : ℕ) (t : Fin (k^n) → T) (ht : ∀ i, test (t i)) :
    everyLeaf test n (leavesEquiv k T n t) := by
  induction n with
  | zero => exact ht 0
  | succ n ih => exact fun i => ih (fun j => t (copyIndex k n (i,j))) (fun j => ht _)

theorem flatEpoch_size (step : Steps k b W G) (M : ℕ) (hm : ∀ j (hj : j<b), (step j hj).size + (2*k+4) ≤ M) :
    (flatEpoch step).size ≤ historyTreeCost k 1 M b :=
  compile_size step b le_rfl (leafFrames k b (W 0)) 0 M
    (every_flat (fun f : Frame (Fin (k^b) × W 0) (W 0) => f.size ≤ 0) b _ (fun _ => le_rfl)) hm

private theorem flat_leaf_state {σ : Type*} [Fintype σ] (rep : Represents A W) (n : ℕ)
    (x : σ → Bool) (c : Fin (k^n) → A 0) (f : Fin (k^n) → Frame σ (W 0))
    (hr : ∀ i, rep 0 ((f i).eval x) (c i)) :
    LeafState rep x n (leavesEquiv k (A 0) n c) (leavesEquiv k (Frame σ (W 0)) n f) := by
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    exact fun i => ih (fun j => c (copyIndex k n (i,j))) (fun j => f (copyIndex k n (i,j))) (fun j => hr _)

/-- Guard and successor specification for the outer traversal, derived from its actual inner
node frames. The guess bits encode precisely one summand of the complete adaptive epoch. -/
theorem flatEpoch_correct (C : Codec S G) (rep : Represents A W) (step : Steps k b W G)
    (correct : LocalCorrect C rep step) (c : Fin (k^b) → A 0) (y : Fin (k^b) → W 0 → Bool)
    (hy : ∀ i, rep 0 (y i) (c i)) (g : Slot k G b → Bool) :
    let raw := Sum.elim (fun p : Fin (k^b) × W 0 => y p.1 p.2) g
    ((flatEpoch step).eval raw (.inr ()) = true ↔ ∃ q, g = flatWord C c q) ∧
    ∀ q, g = flatWord C c q → rep b (fun j => (flatEpoch step).eval raw (.inl j)) ((flatChoice S c).term q) := by
  intro raw
  let x := fun p : Fin (k^b) × W 0 => y p.1 p.2
  let f := fun i : Fin (k^b) => Frame.initial (fun j : W 0 => (i,j))
  have hs (i) : (f i).eval x = y i := funext (Frame.initial_eval _ _)
  have hl := flat_leaf_state rep b x c f (fun i => (hs i).symm ▸ hy i)
  exact semantics C rep step correct b le_rfl _ _ x hl g

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellFieldDecoder

/-! # Reading binary integers from sparse private descriptors

A field is self-delimiting and most-significant digit first. The two stack sweeps double the
current unary magnitude, then add the new digit. Unary scan offsets occur only on the private
tapes. The routine retains the unconsumed descriptor suffix verbatim.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.FieldDecoder

open VPVNP.RAMTape

/-- Self-delimiting binary digits; a zero tag ends the field. -/
def frame : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: frame bs

/-- Accumulated magnitude while reading a big-endian field. -/
def magnitude : ℕ → List Bool → ℕ
  | a, [] => a
  | a, b :: bs => magnitude (2*a + b.toNat) bs

/-- Data stack, running unary integer, and doubling scratch. -/
inductive Port where
  | input | count | scratch
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Private parser labels. No input-dependent natural number is carried in the control. -/
inductive Phase where
  | tag | digit | double (b : Bool) | first (b : Bool) | second (b : Bool)
  | restore (b : Bool) | put (b : Bool) | low (b : Bool) | done | reject
  deriving DecidableEq, Fintype

/-- Complete finite stack table of the field reader. -/
def code : StackCode Port Phase
  | .tag => .pop .input fun b => b.elim .reject fun present => if present then .digit else .done
  | .digit => .pop .input fun b => b.elim .reject Phase.double
  | .double b => .pop .count fun v => if v.isSome then .first b else .restore b
  | .first b => .push .scratch true (.second b)
  | .second b => .push .scratch true (.double b)
  | .restore b => .pop .scratch fun v => if v.isSome then .put b else .low b
  | .put b => .push .count true (.restore b)
  | .low b => if b then .push .count true .tag else .goto .tag
  | .done => .halt true
  | .reject => .halt false

/-- Bank at a sweep boundary, with both integer stacks in unary. -/
def bank (bits : List Bool) (count scratch : ℕ) : Stacks Port
  | .input => bits
  | .count => List.replicate count true
  | .scratch => List.replicate scratch true

private theorem pop_input (bits bits' : List Bool) (a s : ℕ) :
    Function.update (bank bits a s) .input bits' = bank bits' a s := by
  funext k; cases k <;> simp [bank]

private theorem pop_count (bits : List Bool) (a s a' : ℕ) :
    Function.update (bank bits a s) .count (List.replicate a' true) = bank bits a' s := by
  funext k; cases k <;> simp [bank]

private theorem pop_scratch (bits : List Bool) (a s s' : ℕ) :
    Function.update (bank bits a s) .scratch (List.replicate s' true) = bank bits a s' := by
  funext k; cases k <;> simp [bank]

private theorem push_count (bits : List Bool) (a s : ℕ) :
    Function.update (bank bits a s) .count (true :: List.replicate a true) = bank bits (a+1) s := by
  funext k; cases k <;> simp [bank, List.replicate_succ]

private theorem push_scratch (bits : List Bool) (a s : ℕ) :
    Function.update (bank bits a s) .scratch (true :: List.replicate s true) = bank bits a (s+1) := by
  funext k; cases k <;> simp [bank, List.replicate_succ]

local macro "decoder_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_
         | refine StackRuns.cons (.goto rfl) ?_)
  <;> try simp only [bank, List.head?_cons, List.tail_cons, List.tail_replicate, pop_count, pop_scratch,
    push_count, push_scratch, pop_input, List.head?_nil, Option.elim_some, Option.elim_none,
    List.head?_replicate, Nat.succ_ne_zero, dite_false, ite_true, ite_false, ↓reduceIte,
    Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Nat.add_one_sub_one])

private theorem double_run (bits : List Bool) (b : Bool) (a s : ℕ) :
    StackRuns code (3*a+1) (.double b) (bank bits a s)
      (.restore b) (bank bits 0 (2*a+s)) := by
  induction a generalizing s with
  | zero =>
    simp only [mul_zero, zero_add]
    decoder_step
    exact .nil ..
  | succ a ih =>
    rw [Nat.mul_succ, show 3*a+3+1 = (3*a+1)+1+1+1 by omega, Nat.mul_succ]
    decoder_step
    decoder_step
    decoder_step
    rw [show 2*a+2+s = 2*a+(s+1+1) by omega]; exact ih _

private theorem restore_run (bits : List Bool) (b : Bool) (a s : ℕ) :
    StackRuns code (2*s+1) (.restore b) (bank bits a s) (.low b) (bank bits (s+a) 0) := by
  induction s generalizing a with
  | zero =>
    simp only [mul_zero, zero_add]
    decoder_step
    exact .nil ..
  | succ s ih =>
    rw [Nat.mul_succ, show 2*s+2+1 = (2*s+1)+1+1 by omega]
    decoder_step
    decoder_step
    rw [show s+1+a = s+(a+1) by omega]; exact ih _

/-- Exact number of elementary steps for all the binary digits and the terminator. -/
def steps : ℕ → List Bool → ℕ
  | _, [] => 1
  | a, b :: bs => 7*a + 5 + steps (2*a + b.toNat) bs

/-- The finite-control parser expands the compact binary field privately and preserves
the following fields, including for a zero-length digit string and leading zeroes. -/
theorem run (bs suffix : List Bool) (a : ℕ) :
    StackRuns code (steps a bs) .tag (bank (frame bs ++ suffix) a 0) .done
      (bank suffix (magnitude a bs) 0) := by
  induction bs generalizing a with
  | nil =>
    simp only [frame, steps, magnitude, List.cons_append, List.nil_append]
    decoder_step
    exact .nil ..
  | cons b bs ih =>
    let s := frame bs ++ suffix
    have d := double_run s b a 0
    rw [Nat.add_zero] at d
    have r := restore_run s b 0 (2*a)
    rw [Nat.add_zero] at r
    have lo : StackRuns code 1 (.low b) (bank s (2*a) 0) .tag (bank s (2*a+b.toNat) 0) := by
      cases b <;> decoder_step <;> exact .nil ..
    have next := (((d.trans r).trans lo).trans (ih (2*a+b.toNat)))
    rw [steps, show 7*a+5+steps (2*a+b.toNat) bs =
      ((3*a+1 + (2*(2*a)+1) + 1) + steps (2*a+b.toNat) bs)+1+1 by omega]
    simp only [frame, List.cons_append, magnitude]
    decoder_step
    decoder_step
    exact next

private theorem magnitude_ge (a : ℕ) (bs : List Bool) : a ≤ magnitude a bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => exact le_trans (by omega : a ≤ 2*a+b.toNat) (ih _)

/-- The tape cost is linear in the number of digits times the magnitude actually used.
This permits small local offsets to be supplied in a common padded word format. -/
theorem steps_le (a : ℕ) (bs : List Bool) :
    steps a bs ≤ (7*magnitude a bs+5)*bs.length+1 := by
  induction bs generalizing a with
  | nil => simp [steps, magnitude]
  | cons b bs ih =>
    have hg := magnitude_ge (2*a+b.toNat) bs
    have hr := ih (2*a+b.toNat)
    simp only [steps, magnitude, List.length_cons, Nat.mul_succ]
    omega

end CellMacro.FieldDecoder

end BorderVNP
end Computability
end OAI

end
