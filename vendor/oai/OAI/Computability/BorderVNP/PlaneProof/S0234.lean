module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0226
public import OAI.Computability.BorderVNP.PlaneProof.S0200
public import OAI.Computability.BorderVNP.PlaneProof.S0218
public import OAI.Computability.BorderVNP.PlaneProof.S0118
public import OAI.Computability.BorderVNP.PlaneProof.S0211
public import OAI.Computability.BorderVNP.PlaneProof.S0195
public import OAI.Computability.BorderVNP.PlaneProof.S0178
public import OAI.Computability.BorderVNP.PlaneProof.S0227
public import OAI.Computability.BorderVNP.PlaneProof.S0067
public import OAI.Computability.BorderVNP.PlaneProof.S0219
public import OAI.Computability.BorderVNP.PlaneProof.S0111
public import OAI.Computability.BorderVNP.PlaneProof.S0128
public import OAI.Computability.BorderVNP.PlaneProof.S0196
public import OAI.Computability.BorderVNP.PlaneProof.S0223

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ParseBatchWiredGrid

/-! # Within-team links are private before placement on the public deck grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {R r t pins link inner n : ℕ} {Edge : Type} [Fintype Edge]
    (G : Wiring R r t pins link inner n Edge)

omit [Fintype Edge] in
private theorem free_slots_le : r * publicWidth G ≤ r*n :=
  Nat.mul_le_mul_left r ((Nat.le_add_right (publicWidth G) inner).trans G.fits)

/-- Uniform public layout for the actual live fields. There are no public
ports for interior handoffs, sorter messages, zero clamps or trailing padding.
The address block width uses the entire r*n-slot envelope of Section 7.3. -/
noncomputable def wiredGrid {D : ℕ} (q depth : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    Network D (Fin r × Fin (publicWidth G)) (fun _ => 1) :=
  publicGridSlots position (step q (depth+2)) finProdFinEquiv order (fun _ => 1) (r*n) (free_slots_le G)
    (batchVolume n r) (q*(1+3*depth^3))

/-- The precise repeated bottom-grid realization, after every within-team
physical variable has become a private verifier input. Only the public
literal/exterior/pin field ordinals are handed to the placement procedure.
The same term family works over every coefficient ring and all field values. -/
theorem tagged_wired_batch_bundle {Gadget : Type} {D g s : ℕ} (q depth copies : ℕ)
    (d : Fin n) (state : Fin g) (hn : n = d.val+1) (hg : g ≤ 2*n+s+1) (hr : (n+s+2)^24 ≤ r)
    (hedge : Fintype.card Edge ≤ r*inner)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    let M := (wiredGrid G q depth order position).repeatGrid copies
    let Param := GrammarLabel (Fin n × Bool) (Fin g) n
    ∃ (Hidden : Type) (_ : Fintype Hidden) (term : Hidden → M.Tables (Diagonal.CellEntries.Entry Param Gadget)),
      (∀ z, Nonempty (PowerWords (Fin copies × Unit) Param Gadget
        (Nat.clog 2 (r*(2*d.val+1)+1)) M (term z))) ∧
      ∀ (E : Type*) [CommRing E] (values : Gadget → E)
        (x : Fin copies → (Fin r × Fin (publicWidth G)) → Bool),
        (∑ z, M.value (fun v a y => interpret values (term z v a y)) (fun p _ => x p.1 p.2)) =
        ∏ i, MvPolynomial.map (Int.castRingHom E) (∑ int : Edge → Bool,
          ∏ j, labelQuery d state (fun l => readInput (Function.uncurry (source G)) (x i) int (j,l))) := by
  obtain ⟨trees,ht,hv,_⟩ := batched_queries d state hn hg hr
  let c := verifier d trees
  let f := Function.uncurry (source G)
  let c' := Prewire.circuit (projection f) c
  let weight := weightedPin (m := n) (g := g) (r := r) (d := d)
  let w' : WeightSites n g r d → Edge ⊕ _ := fun j => Sum.inr (weight j)
  have hV := (rewire_volume f c weight (card_public_private_le G hedge)).trans hv
  obtain ⟨H,inst,term,words,eqv⟩ := tagged_verifier_bundle (Gadget := Gadget) c' w'
    (batchVolume n r) (q*(1+3*depth^3)) copies hV position (step q (depth+2))
    (inverse_letter q (depth+2)) (short_words q depth) finProdFinEquiv order (r*n) (free_slots_le G)
  refine ⟨H,inst,term,words,?_⟩
  intro E _ values x
  refine (eqv E values x).trans ?_
  apply Finset.prod_congr rfl
  intro i _
  apply congrArg (MvPolynomial.map (Int.castRingHom E))
  refine (rewire_value f c weight BooleanLayout.powerWeight (x i)).trans ?_
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro z _
  exact ht (fun j l => readInput f (x i) z (j,l))

/-- On the actual physical field values the rewired batch factor is the
substituted query product with each interior edge summed exactly once. -/
theorem wired_queries_actual {g : ℕ} (d : Fin n) (state : Fin g)
    (team : Fin (R+1)) (pin : Fin pins → Bool) (ext : Exterior R r link → Bool) :
    (∑ int : Edge → Bool, ∏ j, labelQuery d state (fun l =>
      readInput (Function.uncurry (source G)) (publicBits G team pin ext) int (j,l))) =
      ∑ int : Edge → Bool, ∏ j, labelQuery d state (G.word pin ext int team j) := by
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.prod_congr rfl
  intro j _
  exact congrArg (labelQuery d state) (funext (source_read G team pin ext z j))

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridInitialFactors

/-! # Boolean and unary rows of the initial polynomial batch

Only the designated unary vertices compare a selected wire to an externally reported
use. At all other sites the one-copy truth table is the actual Boolean constraint of
the query verifier. The factor's response is checked against the manuscript's tagged
leaf at that same site and assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Diagonal.CellEntries
open scoped Classical

/-- Acceptance of an initial factor on named lanes and reported unary bits. -/
def Rule.passes {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits} {v : N.Site} :
    Rule N v → (CellBox.Lane N v → Bool) → (Port → Bool) → Bool
  | .truth f, read, _ => f read
  | .unary l port, read, use => read l == use port

/-- The private box checker evaluates the rule on exactly the lane and report addresses
appearing in its public repeat record. -/
theorem accepts_passes {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) {m n : ℕ} (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (v : {v : N.Site // cell v = c}) (bank : ℕ → Bool) (off copy : ℕ) (r : Rule N v.val) :
    accepts N cell c edgeID portID v bank off copy r =
      r.passes (fun l => bank (off+(lane N cell c edgeID portID v l).val))
        (fun p => bank (p.atBit copy 0)) := by cases r <;> rfl

/-- The signed coefficient calculation will tally true reports by their parameter and
power-bit index. Initial Boolean leaves are evaluated directly. -/
def leafPass {A : Type*} (report : A → ℕ → Port) (use : Port → Bool) : Leaf A Empty → Bool
  | .check ok => ok
  | .power p i yes => yes == use (report p i)
  | .scalar g => g.elim

open VPVNP VPVNP.VerifierNetwork ParseBatch ParseBatchTrees ParseBatchVerifier
variable {m g n r : ℕ} (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit)
variable (report : GrammarLabel (Fin m × Bool) (Fin g) n → ℕ → Port)

/-- The sparse descriptor for an actual original batch site. Both the unary location
and its selected input lane use the verifier network's specified embeddings. -/
noncomputable def queryRule (v : (queryLayout d trees).Site) : Rule (queryLayout d trees).network v :=
  if hw : ∃ j : WeightSites m g r d, BooleanLayout.weightSite (verifier d trees) weightedPin j = v then
    let j := hw.choose
    let edge := BooleanLayout.weightEdge (verifier d trees) weightedPin j
    let hd := (BooleanLayout.weightEdge_dst (verifier d trees) weightedPin j).trans hw.choose_spec
    .unary (.inl ⟨⟨edge, Or.inr hd⟩,0⟩) (report j.1 j.2.val)
  else
    .truth (fun read => (CellBox.localRow (queryLayout d trees).network
      (initialLeaf (Gadget := Empty) d trees) v read).accepted)

/-- The actual private factor succeeds exactly on passing Boolean rows and correctly
reported selected unary uses, at their original parameter and count-bit indices. -/
theorem queryRule_passes (v : (queryLayout d trees).Site)
    (read : CellBox.Lane (queryLayout d trees).network v → Bool) (use : Port → Bool) :
    (queryRule d trees report v).passes read use =
      leafPass report use (CellBox.localRow (queryLayout d trees).network
        (initialLeaf (Gadget := Empty) d trees) v read) := by
  by_cases h : ∃ j : WeightSites m g r d, BooleanLayout.weightSite (verifier d trees) weightedPin j = v
  · simp only [queryRule,h,dite_true,Rule.passes,CellBox.localRow,initialLeaf,leafPass]
  · simp only [queryRule,h,dite_false,Rule.passes,CellBox.localRow,initialLeaf,leafPass,Leaf.accepted]

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochRoundPlacedFinish

/-!
# Rounding the last physical node of a shortening epoch

The charge mask in the rounding estimate contains precisely the positive
charged segments, including all and only the midpoint records used by the
physical node. Every sewn output has the canonical quotient midpoints needed
by this identification.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PlacedPack

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round CombiningStep Finset
open scoped Classical

variable {D d : ℕ} {I : Type} [Fintype I] {P : Type} {R : Type*} {bits : P → ℕ} (p : PlacedPack D P bits R I d)

/-- Geometrically coincident edges have zero weighted length. -/
theorem positive_length : chargedLength p.pack.layout p.site p.active = p.length := by
  unfold chargedLength length
  apply sum_congr rfl
  intro e _
  by_cases h : p.site (p.pack.layout.src e) = p.site (p.pack.layout.dst e)
  · simp [active,h]
  · simp [active,h]

/-- The output midpoints are the quotient midpoints used by the rounding estimate. -/
def canonical : Prop := ∀ e, p.midpoint e = surfaceMidpoint
  (p.site (p.pack.layout.src e)) (p.site (p.pack.layout.dst e))

/-- The output charge mask and exact quotient midpoints identify the recurrence's X with the
tile concentration on which the final rounding estimate acts. -/
theorem final_coordinates {l : ℕ} (η : d+1 = l) (hc : p.canonical) :
    chargedLength p.pack.layout (levelCast η ∘ p.site) p.active = p.length ∧
    tileConcentration (midpointMass (by omega) (levelCast η ∘ p.site) p.active) = p.concentration := by
  subst l
  refine ⟨p.positive_length,?_⟩
  have h := p.active_midpoint_concentration p.active p.active_iff
  have hm (e : Wires p.pack p.active) : p.midpoint e.val =
      surfaceMidpoint (p.site (p.pack.layout.src e.val)) (p.site (p.pack.layout.dst e.val)) := hc e.val
  simp_rw [hm] at h
  convert! h using 1

end Shortening.PlacedPack

namespace Shortening.PlacedStep

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch
variable {D m k d d' : ℕ} {I : Type} [Fintype I] [NeZero D] {P B : Type} [Fintype B] {bits : P → ℕ} {K : Type*} [Field K]
    {child : Fin k → PlacedPack D P bits K I d} (s : PlacedStep m B d' child)
    (e : PaidIdentity K D m)

/-- The final physical node satisfies the midpoint convention on every attained histogram. -/
theorem result_canonical (i : s.Index e) : (s.result e i).canonical := fun _ => rfl

end Shortening.PlacedStep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenMeasuredRound

/-!
# The measured physical combining round

For every sufficiently long finite motion table we fix a depth floor and
two constants before choosing the fan-in or the networks. We choose a
single motion of each actual child, realize the canonical crossing, and
supply the exact geometric and count measurements for both rows of (6.3).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Filter Set
open scoped Classical Topology BorderVNP.Epoch.Cube

variable {D : ℕ} [NeZero D] {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) {K : Type*}

/-- A physical certificate for any particular labeled sample satisfying (6.2).
This form accepts the labels and the motion choices of the public reconstruction. -/
theorem eventually_measured_samples {ν : ℝ} (hh : 0 ≤ h) (hη : η ≤ ν/4) :
    ∀ᶠ n in atTop, ∃ l : ℕ, ∃ u : ℝ, 0 ≤ u ∧ ∀ d ≥ l, ∀ {k m : ℕ} (hk : 0 < k)
      {P : Type} {bits : P → ℕ} (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n)),
      let input := fun i => (child i).pack
      let active := fun i => (child i).active
      let sites := childSites child
      ∀ (L : Labels B input active sites)
        (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
        (v : ℝ),
        Real.sqrt (Fintype.card (Cube D → Deck (d+1))) * Real.sqrt (binEnergy fun a =>
          SeedIntervals.count (parallelPacks input).layout (jointBin input (B.tag input active L.kind L.lift) ω) a / k -
          binMean input (B.tag (d := d+1) (n := n) input active L.kind L.lift) (sampleProb (d+1) n) a) ≤
          v * PlacedStep.childMaximum child hk / Real.sqrt k →
        ∃ (g : Placement (m := m) (parallelPacks input)
          (jointBin input (B.tag input active L.kind L.lift) ω)
          (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart)
          (Cube D) (SurfaceHost (Cube D) (d+1))),
        g.old = movedOld input ω sites ∧
        g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart ∧
        g.project = (fun a => tileProject a.1) ∧
        Nonempty (PlacedStep.Measurements (B.placedStep child L ω g) hk h ν u v) := by
  obtain ⟨δ,hδ,hmin⟩ := B.exists_minLength
  obtain ⟨l₀,hsample⟩ := eventually_length (I := Cube D) (2*h) (by linarith)
  filter_upwards [B.eventually_fitted (K := K) hh hη] with n fitted
  obtain ⟨l₁,fit⟩ := fitted
  refine ⟨max l₀ l₁,δ⁻¹,(inv_pos.mpr hδ).le,?_⟩
  intro d hd k m hk P bits child input active sites L ω v dev
  obtain ⟨g,hold,hchart,hproject,hfits,half⟩ :=
    fit d (by omega) (m := m) input active sites L ω
  let step := B.placedStep child L ω g
  obtain ⟨oldMid,addr,midpoint,center⟩ := B.physical_midpoints input active sites L ω g hold hchart hproject
  have hlen (w : Active input active) (s : PackSample (lattice 1) elliptic (Cube D) (d+1) n) :
      dist (sampleMove s (sites w.1 ((input w.1).layout.src w.2.val)))
        (sampleMove s (sites w.1 ((input w.1).layout.dst w.2.val))) = B.length (L.kind w) := by
    rw [← L.src w,← L.dst w]
    exact hsample (d+1) (by omega) n _ _ _
      (mul_le_mul_of_nonneg_left (B.short _ (L.kind w).property) (by norm_num))
  have norm := B.tag_mean_norm input active L.kind L.lift hδ hmin sites ω hlen
  let mean := binMean input (B.tag (d := d+1) (n := n) input active L.kind L.lift) (sampleProb (d+1) n)
  have hi : g.input (parallelPacks input) step.bin step.perm =
      chargedLength (parallelPacks input).layout (movedOld input ω sites) (fun c => (step.bin c).isSome) :=
    congrArg (fun z => chargedLength (parallelPacks input).layout z (fun c => (step.bin c).isSome)) hold
  refine ⟨g,hold,hchart,hproject,⟨{
    mean := mean
    oldMid := oldMid
    addr := addr
    keeps := B.keeps_length child L ω g hchart
    fits := hfits
    midpoint := midpoint
    center := center
    half := half
    norm := ?_
    deviation := dev
  }⟩⟩
  exact norm.trans_eq (congrArg (fun z : ℝ => δ⁻¹*(z/k)) hi.symm)

/-- The fixed cutoffs and quantitative factors for a whole physical K-way step.
Each output is the concrete placement in the public prepared charts, and its
certified measurements refer to that very placement. -/
theorem eventually_measured {ν : ℝ} (hh : 0 ≤ h) (hη : η ≤ ν/4) :
    ∀ᶠ n in atTop, ∃ l : ℕ, ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ ∀ d ≥ l, ∀ {k m : ℕ} (hk : 0 < k)
      {P : Type} {bits : P → ℕ} (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n)),
      (∀ i w, Catalog.relative (d+2*n) ((child i).site w) ∈ S) →
      (∀ i c, (child i).charged c = true →
        dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c)) ≤ 2*h) →
      (∀ i c, (child i).active c = true →
        dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
          dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) →
      let input := fun i => (child i).pack
      let active := fun i => (child i).active
      let sites := childSites child
      ∃ (L : Labels B input active sites)
        (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
        (g : Placement (m := m) (parallelPacks input)
          (jointBin input (B.tag input active L.kind L.lift) ω)
          (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart)
          (Cube D) (SurfaceHost (Cube D) (d+1))),
        g.old = movedOld input ω sites ∧
        g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart ∧
        g.project = (fun a => tileProject a.1) ∧
        Nonempty (PlacedStep.Measurements (B.placedStep child L ω g) hk h ν u v) := by
  filter_upwards [B.eventually_measured_samples (K := K) hh hη] with n sample
  obtain ⟨l₁,u,hu,cert⟩ := sample
  obtain ⟨N,choose⟩ := B.choose_child_samples n
  refine ⟨max 1 l₁,u,N,hu,Nat.cast_nonneg _,?_⟩
  intro d hd k m hk P bits child hc hshort hmid input active sites
  cases d with
  | zero => omega
  | succ d =>
    have : NeZero k := ⟨Nat.ne_of_gt hk⟩
    obtain ⟨L⟩ := B.exists_childLabels child hc hshort
    let X := PlacedStep.childMaximum child hk
    have hX (i : Fin k) : (child i).concentration ≤ X := Finset.le_sup' (s := (Finset.univ : Finset (Fin k)))
      (fun i => (child i).concentration) (Finset.mem_univ i)
    obtain ⟨ω,dev⟩ := choose d child L hmid X (((child ⟨0,hk⟩).nonneg.2).trans (hX ⟨0,hk⟩)) hX
    exact ⟨L,ω,cert (d+1) (by omega) hk child L ω N dev⟩

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenCatalogCertificates

/-!
# Keeping additional certificates for the same selected physical operations

A sampled placement can prove both the motion measurements and a public
record update. The program below selects a single jointly certified
operation at every realized child tuple. Thus a capacity or public-row
estimate proved for those same placements remains available after all
adaptive histograms have been chosen.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Epoch PlacedStep
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {I P : Type} [Fintype I] {K : Type*} [Field K]
    {bits : P → ℕ} {e : PaidIdentity K D m} {hCap hSaving ν : ℝ}

/-- Choose all finite templates together with their stronger stage
certificates before selecting a level or fan-in. The successor catalog
is the successor of the same certified template. -/
theorem exists_stage_path_with (b : ℕ) (initial : Finset (HyperbolicHost I))
    (certificate : ∀ S, StageTemplate e I hCap hSaving ν S → Prop)
    (prepare : ∀ S, ∃ t : StageTemplate e I hCap hSaving ν S, certificate S t) :
    ∃ path : StagePath b e I hCap hSaving ν, path.catalog 0 = initial ∧
      ∀ i, certificate (path.catalog i.val) (path.pattern i) := by
  let T := fun S => {t : StageTemplate e I hCap hSaving ν S // certificate S t}
  obtain ⟨p,hp⟩ := exists_prepared_path T (fun _ t => t.val.nextSites)
    (fun S => (prepare S).elim fun t ht => ⟨⟨t,ht⟩⟩) b initial
  exact ⟨⟨p.catalog,fun i => (p.pattern i).val,p.next⟩,hp,fun i => (p.pattern i).property⟩

namespace Program

variable {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}

/-- Choose and store one concrete step satisfying an arbitrary joint
certificate on the original child tuple. Every local coefficient table,
midpoint, and charged edge is the one from that chosen result. -/
theorem exists_with
    (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (certificate : ∀ (i : Fin b) (c : Fin k → Prepared good i.val),
      PlacedStep m (B i) (depth (i.val+1)) (fun j => (c j).val) → Prop)
    (select : ∀ (i : Fin b) (c : Fin k → Prepared good i.val),
      ∃ s : PlacedStep m (B i) (depth (i.val+1)) (fun j => (c j).val), certificate i c s ∧
        ∀ q : s.Index e, good (i.val+1) (s.result e q)) :
    ∃ F : Program (B := B) e (fun n (p : Prepared good n) => p.val),
      (∀ i c, certificate i c (F.step i c)) ∧
      ∀ i c q, (F.advance i c q).val = (F.step i c).result e q := by
  choose step cert closed using select
  exact ⟨ofClosed e good step closed,cert,fun _ _ _ => rfl⟩

end Program

namespace StagePath

variable (path : StagePath b e I hCap hSaving ν) (last high : ℕ)

set_option maxHeartbeats 800000 in
/-- Select one program carrying both the analytic measurements and any
additional public or resource certificate for the very same stage choices.
The additional selection premise is on a single physical operation per
child tuple, before the profile is chosen. -/
theorem exists_program_with (hk : 0 < k)
    (extra : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val),
      PlacedStep m (path.pattern i).Bin (path.depths last high (i.val+1)) (fun j => (c j).val) → Prop)
    (select : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val),
      ∃ s : PlacedStep m (path.pattern i).Bin (path.depths last high (i.val+1)) (fun j => (c j).val),
        Nonempty (Measurements s hk hSaving ν (path.pattern i).meanFactor (path.pattern i).motionFactor) ∧
        extra i c s ∧ ∀ q : s.Index e, Catalog.PlacedAt (path.catalog (i.val+1)) hCap (s.result e q)) :
    ∃ F : Program (B := fun i => (path.pattern i).Bin) e (fun n (p : path.State P bits k last high n) => p.val),
      (∀ i c, Nonempty (Measurements (F.step i c) hk hSaving ν (path.pattern i).meanFactor
        (path.pattern i).motionFactor)) ∧ (∀ i c, extra i c (F.step i c)) ∧
      ∀ i c q, (F.advance i c q).val = (F.step i c).result e q := by
  let good := fun n (p : PlacedPack D (Port k P n) (width bits k n) K I (path.depths last high n)) =>
    Catalog.PlacedAt (path.catalog n) hCap p
  let cert := fun (i : Fin b) (c : Fin k → Program.Prepared good i.val)
      (s : PlacedStep m (path.pattern i).Bin (path.depths last high (i.val+1)) (fun j => (c j).val)) =>
    Nonempty (Measurements s hk hSaving ν (path.pattern i).meanFactor (path.pattern i).motionFactor) ∧ extra i c s
  have pick (i : Fin b) (c : Fin k → Program.Prepared good i.val) :=
    (select i c).imp fun s hs => show cert i c s ∧ ∀ q : s.Index e, good (i.val+1) (s.result e q) from
      ⟨⟨hs.1,hs.2.1⟩,hs.2.2⟩
  obtain ⟨F,hF,hstore⟩ := Program.exists_with (B := fun i => (path.pattern i).Bin) good cert pick
  exact ⟨F,fun i c => (hF i c).1,fun i c => (hF i c).2,hstore⟩

end StagePath
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSpecializedDense

/-! # Specializing a full history on the true sorted physical layouts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseReplay

open Crossing Shortening Adaptive Packing PackedHistoryCircuit.Normalized
open scoped BigOperators Classical

set_option maxHeartbeats 2000000

variable {D m k exp : ℕ} [NeZero D] {I P : Type} [Fintype I]
    {bits : P → ℕ} {Team Param Gadget K E : Type} [Fintype Team] [Fintype Param]
    [Field K] [Field E]


variable {steps : ℕ} {A : ℕ → Type*} {Bin : Fin steps → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e : PaidIdentity K D m} (F : PackedHistoryCircuit.Normalized.Program (B := Bin) e view)

/-- Enumerate the ordered batch of original team positions at this stage. -/
local instance denseReplayPortFinite {n : ℕ} : Fintype (Port k Team n) := Replay.batchFinite k Team n

/-- Site, cable, external port and assignment bijections of the actual output save. -/
def Saved :=
  ∀ (i : Fin steps) (c : Fin k → A i.val) (q : (F.stage i c).Index e),
    Storage ((F.stage i c).result e q).pack.layout (view (i.val+1) (F.advance i c q)).pack.layout

variable (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)
    (save : Saved F)

/-- Apply the allocator in its sorted input order and store its actual output. -/
noncomputable def move :
    Replay.PublicTransition F.system (fun n a => (view n a).pack.layout) Team Param Gadget exp :=
  fun n hn c tags q => (save ⟨n,hn⟩ c q).tracked (stageOutput (F.stage ⟨n,hn⟩ c) tags e y hy pos q)

/-- The public sorted program and the independently specialized scalar tables
compute the same expansion on the same public histogram indices. -/
theorem move_exact (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i) :
    Replay.PublicTransition.Exact F.system (fun n a => (view n a).pack.layout)
      (move (Team := Team) (Param := Param) (exp := exp) F y hy pos save) values := by
  intro n hn c tags x
  let i : Fin steps := ⟨n,hn⟩
  refine (stage_sum (F.stage i c) tags e y hy pos values lookup x).trans ?_
  apply Finset.sum_congr _ (fun q _ => (Storage.tracked_tensor (save i c q)
    (stageOutput (F.stage i c) tags e y hy pos q) values x).symm)
  exact congrArg (@Fintype.elems ((F.stage i c).Index e)) (Subsingleton.elim _ _)

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenCompiledChildChoice

/-! # The compiled samples at the measured child midpoint radius -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Packing PackMotions Framed
open scoped Classical BorderVNP.Epoch.Cube

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)

set_option maxHeartbeats 1400000 in
/-- The physical samples chosen on the trace wires satisfy the exact
deviation hypothesis of the measured shortening step. Their radius constant
is chosen before the depth, fan-in, count width, and children. -/
theorem compiledChildSample_frames :
    ∃ N P C e : ℕ, 0 < P ∧ ∀ d k w : ℕ, 0 < d → ∀ hk : 0 < k, P < 2^w →
      ∃ f : VPVNP.VerifierNetwork.Frame (PackTables B.Bin q (d+1) m w k) (PackTracePins B.Bin q (d+1) m w k),
        f.size ≤ 1+k*(Fintype.card (Cube D → Deck (d+1))*C*(d+1+w+1)^e) ∧
        ∀ {Port : Type} {bits : Port → ℕ} {K : Type*} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n)),
          let input := fun i => (child i).pack
          let active := fun i => (child i).active
          ∀ (L : Labels B input active (childSites (d := d) (n := n) child)),
            (∀ i c, (child i).active c = true → dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
              dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) →
            ∀ (z : PackTables B.Bin q (d+1) m w k → Bool) (H : ℕ),
              tableCount z = B.deckCounts input active L.kind L.lift enum index →
              (∀ i j b g, B.deckCounts (d := d+1) input active L.kind L.lift enum index i j b g ≤ H) →
              packRunWidth (Fintype.card (Cube D → Deck (d+1))) P k H ≤ w →
              ∃ (choice : Fin k → Fin m) (deck : Fin k → Fin q → Deck (d+1)),
                let tags := B.tag (d := d+1) (n := n) input active L.kind L.lift
                let ω := fun i => deckSample enum index (choice i,deck i)
                (∀ i j, f.eval z (.inr (i,.inl j)) = true ↔ j = choice i) ∧
                (∀ i b, f.eval z (.inr (i,.inr b)) = keyWord q (d+1) (deck i) b) ∧
                (∀ b g, ParseBatchSort.value (fun s => f.eval z (.inl (.inl (b,g,s)))) =
                  SeedIntervals.count (parallelPacks input).layout (jointBin input tags ω) (g ∘ enum.symm,b)) ∧
                Real.sqrt (Fintype.card (Cube D → Deck (d+1))) * Real.sqrt (binEnergy fun a =>
                  SeedIntervals.count (parallelPacks input).layout (jointBin input tags ω) a / k -
                  binMean input tags (sampleProb (d+1) n) a) ≤
                  (N : ℝ)*PlacedStep.childMaximum child hk / Real.sqrt k := by
  obtain ⟨N,energy⟩ := B.child_sample_energy n
  obtain ⟨P,C,e,hP,make⟩ := B.compiledSample_frames enum index
  refine ⟨N,P,C,e,hP,?_⟩
  intro d k w hd hk hw
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨f,hf,choose⟩ := make k (d+2) w hk (by omega) hw
    refine ⟨f,hf,?_⟩
    intro Port bits K child input active L hm z H hz hcounts hwidth
    obtain ⟨j,deck,flags,keys,counts,dev⟩ := choose input active L.kind L.lift z H hz hcounts hwidth
    let X := PlacedStep.childMaximum child hk
    have hX (i : Fin k) : (child i).concentration ≤ X := Finset.le_sup'
      (s := (Finset.univ : Finset (Fin k))) (fun i => (child i).concentration) (Finset.mem_univ i)
    have hX₀ : 0 ≤ X := ((child ⟨0,hk⟩).nonneg.2).trans (hX ⟨0,hk⟩)
    refine ⟨j,deck,flags,keys,counts,dev ((N : ℝ)*X) (mul_nonneg (Nat.cast_nonneg _) hX₀) ?_⟩
    intro i a
    exact (energy d child L hm i ((index a).1,(index a).2,1)).trans (pow_le_pow_left₀
      (mul_nonneg (Nat.cast_nonneg N) (child i).nonneg.2) (mul_le_mul_of_nonneg_left (hX i) (Nat.cast_nonneg N)) 2)

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenDenseEpoch

/-!
# The quantitative epoch for stable-order input sorting and physical storage

These are the actual histories of the publicly ordered allocator. Both
coordinates are taken on its true output networks, and the error term
uses the concentrations of those histories' K predecessor networks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Filter Topology Shortening Adaptive PlacedStep
open scoped Classical

universe u

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] {bits : P → ℕ}
variable {A : ℕ → Type u} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
variable {e : PaidIdentity K D m} {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}

namespace Program

variable (F : Program (B := B) e view)

/-- Physical length and concentration on the exact normalized histories. -/
noncomputable def batch : Batch k :=
  F.system.batch (fun j p => (view j p).length) (fun j p => (view j p).concentration)

/-- Each measured sorted child tuple and its actual saved histogram satisfy
the stage inequalities on the same node used in the tensor expansion. -/
theorem stageBounds {hk : 0 < k} {r V : ℝ} {C : Fin b → ℝ}
    (rows : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e),
      let W := (∑ j, (view i.val (c j)).length) / k
      let X := childMaximum (fun j => view i.val (c j)) hk
      ((F.stage i c).result e q).length / k ≤ r*W + C i * (Real.sqrt k)⁻¹ * X + C i * V ∧
      ((F.stage i c).result e q).concentration / k ≤ C i * (W + (Real.sqrt k)⁻¹ * X)) :
    F.batch.StageBounds hk r V C := by
  intro i z
  let c := fun j => (F.system.layer i.val).state (z.1 j)
  let q : (F.stage i c).Index e := z.2.2
  change (view (i.val+1) (F.advance i c q)).length / k ≤ _ ∧
    (view (i.val+1) (F.advance i c q)).concentration / k ≤ _
  rw [F.length i c q,F.concentration i c q]
  exact rows i c q

end Program

/-- The normalized length and concentration of every actual adaptive history.
The initial coefficients L and A are independent of the number of rounds.
The measurements are on the chosen input motions, before any matching or
profile expansion, and the bound is on the installed output networks. -/
theorem exists_physical_epoch (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ (L A : ℝ), 0 ≤ L → 0 ≤ A → ∃ b : ℕ, 0 < b ∧
    ∀ (B : Fin b → Type) [∀ i, Fintype (B i)] (u v : Fin b → ℝ) (Cin Cout : ℝ),
    (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → 0 ≤ Cin → 0 ≤ Cout →
    ∃ weight : ℝ, 0 < weight ∧ ∃ E : ℝ, 0 < E ∧ ∀ᶠ k : ℕ in atTop, ∃ hk : 0 < k,
    ∀ {P : Type} {bits : P → ℕ} {states : ℕ → Type u} (depth : ℕ → ℕ)
      (view : ∀ n, states n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))
      (F : Program (B := B) e view) (M V : ℝ), 0 ≤ M → 0 ≤ V →
      (∀ i : Fin b, (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ V) →
      (∀ i c, Nonempty (Stage.Measurements (F.stage i c) hk h ν (u i) (v i))) →
      ∀ a : Leaves k (states 0) b,
      allLeaves (fun z => (view 0 z).length ≤ M * L ∧ (view 0 z).concentration ≤ M * (Cin/weight)) b a →
      ∀ q : (F.system.histories b le_rfl a).Index,
        let p := view b ((F.system.layer b).state ((F.system.histories b le_rfl a).term q))
        (A*p.length + weight*Cout*p.concentration) / (k : ℝ)^b ≤ M/2 + E*V := by
  obtain ⟨ν,hν,h,hh,calibrate⟩ := Stage.measured_rows (I := I) e hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro L A hL hA
  obtain ⟨b,hb,bound⟩ := exists_epoch_of_stage_bounds hν hL hA
  refine ⟨b,hb,?_⟩
  intro B _ u v Cin Cout hu hv hin hout
  choose C hC rows using fun i : Fin b => calibrate (B i) (u i) (v i) (hu i) (hv i)
  obtain ⟨weight,hw,E,hE,late⟩ := bound C Cin Cout hC hin hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [late] with k atK
  obtain ⟨hk,atK⟩ := atK
  refine ⟨hk,?_⟩
  intro P bits states depth view F M V hM hV htiles measure a ha q
  let W := fun n x => (view n x).length
  let X := fun n x => (view n x).concentration
  let test := fun z : states 0 => W 0 z ≤ M*L ∧ X 0 z ≤ M*(Cin/weight)
  let T := F.system.batchFrom W X test
  have stage := F.stageBounds (hk := hk) (C := C) (V := V)
    (r := max 0 (1-(ν/2)/2)) (fun i c q => rows i hk (fun j => view i.val (c j))
      (F.stage i c) (measure i c).some V (htiles i) q)
  have restricted := F.system.stageBounds_batchFrom W X test stage
  let t := (F.system.histories b le_rfl a).term q
  let node : T.Packs b := ⟨t,F.system.fromInputs_histories test b le_rfl a ha q⟩
  exact atK T M V hM hV (fun j _ z => (view j ((F.system.layer j).state z.val)).nonneg)
    restricted (fun z => z.property) node

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGlobalClock

/-! # Transporting global binary identifiers in the physical private-cell call

A global row identifier or pointer may have magnitude polynomial in the batch size.
Only its binary width enters this estimate. Locally expanded wire addresses and repetition
counts retain the separate per-cell numeric bounds used by the validator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

/-- A scalar transported in a machine word has at most the word's width in digits.
The fixed packet tags require two digits even at a smaller machine width. -/
theorem words_width (D : Directory) (p w : ℕ) (h : RawFields D p (2^w-1)) :
    ∀ v ∈ words D p, v.size ≤ max w 2 := by
  intro v hv
  rw [Nat.size_le]
  apply (words_bounded D p h _ hv).trans_lt
  apply max_lt_iff.mpr
  have hw := Nat.pow_le_pow_right (show 0 < 2 by decide) (le_max_left w 2)
  have h2 := Nat.pow_le_pow_right (show 0 < 2 by decide) (le_max_right w 2)
  have hp := pow_pos (show 0 < (2:ℕ) by decide) w
  norm_num at h2
  omega

end CellSparse.Packet

namespace RoutingISA.CompactPacket

open Filter TeamScales CellSparse CellMacro CellMacro.Generator RationalHitting.StackLanguage

private theorem regroup (a x l : ℕ) : a*(3*x*l) = 3*a*(x*l) := by ring

/-- The word and step allowances with arbitrary global scalars in the packed input.
Their binary widths, and the measured original-packet translation time, may grow with
the batch word width. -/
theorem eventually_global_clock (A B j : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w p t : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
      ∀ (D : Directory) (ext : List Bool), ext.length ≤ E →
      D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
      Packet.storedMass D ≤ A*(M+1)^2 → (∀ v ∈ Packet.words D p, v.size ≤ B*(logWidth r n+1)^j) →
      t ≤ B*(M+E+1)^96*(logWidth r n+1)^j →
      (CompactFrame.pack w (Packet.input D p ext)).length ≤ width n (1/2) ∧
      let s := D.program p
      let ops := (CompactMachine.withExternal ext s).expand []
      2*(3*((CompactFrame.pack w (Packet.input D p ext)).length*w)+
        generationCost 8 (Packet.bits D p) ext s t + (2*(stream ops).length+1) + budget ops) ≤ n^25 := by
  let P := (8*A+4)*(4*B+4)+1
  let C := B+42*P+34
  obtain ⟨ω,hω,room⟩ := eventually_compiled_load_log A C j
  refine ⟨ω,hω,?_⟩
  filter_upwards [room] with n hn
  intro r M E w p t hr hrω hM hE hw hwn D ext he st hf hc hg hstore hwidth ht
  let X := M+E+1
  let Y := (M+1)^2+E+1
  let L := (logWidth r n+1)^j
  have hL : 1 ≤ L := Nat.one_le_pow _ _ (by omega)
  have hY : (M+1)^2 ≤ Y := by dsimp [Y]; omega
  have hExt : 1+ext.length ≤ Y*L := (show 1+ext.length ≤ Y by dsimp [Y]; omega).trans
    (Nat.le_mul_of_pos_right _ hL)
  have hbits := Packet.input_length_from_static D p ext st hstore hwidth
  have hwide : 4*(B*L)+4 ≤ (4*B+4)*L := by rw [Nat.add_mul,Nat.mul_assoc]; omega
  have hproduct : (8*A+4)*(M+1)^2*(4*(B*L)+4) ≤ ((8*A+4)*(4*B+4))*(Y*L) := by
    calc _ ≤ (8*A+4)*Y*((4*B+4)*L) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hY) hwide
         _ = _ := by rw [Nat.mul_mul_mul_comm]
  have hpay : (Packet.input D p ext).length ≤ P*(Y*L) := by
    rw [show P*(Y*L) = ((8*A+4)*(4*B+4))*(Y*L)+Y*L from Nat.succ_mul ..]
    change _ ≤ (8*A+4)*(M+1)^2*(4*(B*L)+4)+1+ext.length at hbits
    omega
  have metaLen : (Packet.bits D p).length ≤ (Packet.input D p ext).length := by
    simp [Packet.input,codeWord_length]; omega
  let T := X^96*L
  have hx : 1 ≤ X := by dsimp [X]; omega
  have hx96 : X ≤ X^96 := by simpa only [pow_one] using Nat.pow_le_pow_right hx (show 1 ≤ 96 by decide)
  have hs96 := (Nat.pow_le_pow_left (show M+1 ≤ X by dsimp [X]; omega) 2).trans
    (Nat.pow_le_pow_right hx (show 2 ≤ 96 by decide))
  have hY96 : Y ≤ 3*X^96 := by
    dsimp only [Y]
    have : E ≤ X := by dsimp [X]; omega
    omega
  have hmeta : (Packet.bits D p).length ≤ 3*P*T :=
    (metaLen.trans hpay).trans ((Nat.mul_le_mul_left P (Nat.mul_le_mul_right L hY96)).trans_eq (regroup P (X^96) L))
  have hxT := hx96.trans (Nat.le_mul_of_pos_right _ hL)
  have heT : ext.length ≤ T := he.trans ((show E ≤ X by dsimp [X]; omega).trans hxT)
  have hT : 1 ≤ T := hx.trans hxT
  have htime : t ≤ B*T := by simpa only [T,Nat.mul_assoc] using ht
  have extra : t+14*(Packet.bits D p).length+12*ext.length+22 ≤ C*X^96*L := by
    rw [show C*X^96*L = C*T from Nat.mul_assoc ..]
    dsimp only [C]; simp only [Nat.add_mul,Nat.mul_assoc] at hmeta ⊢; omega
  have hlen := hpay.trans (Nat.mul_le_mul_right (Y*L) (show P ≤ C by dsimp [C]; omega))
  rw [← Nat.mul_assoc] at hlen
  obtain ⟨hq,hclock⟩ := hn r M E w p hr hrω hM hE hw hwn D st hf hc hg _ _ hlen extra
  refine ⟨hq,?_⟩
  have h := packet_work D p t ext
  dsimp only at h ⊢
  omega

end RoutingISA.CompactPacket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankInheritedCharges

/-! # Cumulative local resource charges of a chosen physical histogram

At a retained site we keep its prior syntax and private payload once and
reserve a slab for its old incident cable words and external ports. The
band ties use one equality per distinct live hook or retained cable at each
incident site. At a seed site we charge its frozen guard and box syntax, its
one-copy private table, and its multiplicity-dependent bank and visits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals BankCharges
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Fixed contribution of a complete seed packet, its stored one-copy table,
its public record syntax and its resolved one-copy factor sweep. -/
noncomputable def staticLoad (first : Fin D × Bool) (v : TemplateSite e) :=
  wordCount e first v + guardNodes e first v + stored e v + sweepNodes e v

private noncomputable def templateBound := ∑ u : Fin D × Bool, ∑ v : TemplateSite e, staticLoad e u v

private theorem staticLoad_le (first : Fin D × Bool) (v : TemplateSite e) :
    staticLoad e first v ≤ templateBound e :=
  (Finset.single_le_sum (fun i _ => Nat.zero_le (staticLoad e first i)) (Finset.mem_univ v)).trans
    (Finset.single_le_sum (fun u _ => Nat.zero_le (∑ i, staticLoad e u i)) (Finset.mem_univ first))

/-- Fixed per-epoch multiplier for all guard, table, staging and visit costs.
It is chosen before the field-valued packs, selected profile and tile test. -/
noncomputable def loadMultiplier := 1 + 1100 + templateBound e + (1 + BankCharges.bound e)

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev G := (output e p bin perm positive first q).layout

/-- Only the retained and hook wires are joined to the prior or gathered bank.
On a cut self-loop the old table reads its source hook. The fixed profile-internal
cables already have ties in their frozen packets. -/
def gathered : (G e p bin perm positive first q).Site → (G e p bin perm positive first q).Edge → Prop
  | .inl old, .inl (.inr c) => p.layout.src c.val.1 ≠ old
  | _, .inl _ | _, .inr (.inl _) => True
  | _, .inr (.inr _) => False

/-- Every retained site inherits its previous static metadata once. Every
new site contributes its fixed table and packet. The tie allowance covers
one public equality guard and its serialized fields. -/
noncomputable def nextPrior (prior : p.layout.Site → ℕ) (v : (G e p bin perm positive first q).Site) :=
  Sum.elim prior (fun z : Σ _ : A, TemplateSite e => staticLoad e first z.2) v +
    1100 * tieRows (G e p bin perm positive first q) (gathered e p bin perm positive first q v) v

/-- Actual cumulative payload allowance. The prior site's area is carried
once. Its old cable and port words are staged once, and a new site's rectangular
bank and its expanded paid visits are charged at the selected multiplicity. -/
noncomputable def nextPayload (payload : p.layout.Site → ℕ) : (G e p bin perm positive first q).Site → ℕ
  | .inl old => payload old + (incidentWidth p.layout old + portWidth p.layout old)
  | .inr ⟨a,v⟩ => volume e (blocks p.layout bin perm m a) (q a).val v

private theorem oldSlab_le (prior payload : (G e p bin perm positive first q).Site → ℕ) (v : p.layout.Site) :
    incidentWidth p.layout v + portWidth p.layout v ≤
      localRecords (G e p bin perm positive first q) true prior payload (fun u => u = .inl v) := by
  let L := G e p bin perm positive first q
  let old : L.Site := .inl v
  have hw := output_incidentWidth_le e p bin perm positive first q v
  have hp := output_portWidth e p bin perm positive first q v
  apply (Nat.add_le_add hw hp.symm.le).trans
  have h := local_incidence_le L true prior payload old (fun _ => True) L.width bits
    (fun c => Nat.le_add_left _ 1) (fun t => Nat.le_add_left _ 1)
  let equiv : Inherited.Incident L old ≃ {c : L.Edge // True ∧ (L.src c = old ∨ L.dst c = old)} :=
    Equiv.subtypeEquivRight fun _ => ⟨fun hc => ⟨trivial,hc⟩,And.right⟩
  have he := Fintype.sum_equiv equiv (fun c => L.width c.val) (fun c => L.width c.val) (fun _ => rfl)
  refine (Nat.add_le_add_right he.le _).trans ?_
  convert! h using 1
  congr! 3

/-- Complete local history and payload on any region of an actual sewn output.
The right hand side uses the retained physical-record estimate for that very
histogram. In particular the multiplier is independent of the attained copy
counts, the number of sites and the cover level. -/
theorem output_load_le (ex : Bool) (prior payload : p.layout.Site → ℕ)
    (test : (G e p bin perm positive first q).Site → Prop) :
    localRecords (G e p bin perm positive first q) ex
        (nextPrior e p bin perm positive first q prior) (nextPayload e p bin perm positive first q payload) test ≤
      loadMultiplier e * localRecords (G e p bin perm positive first q) ex
        (Sum.elim prior (fun _ => 0))
        (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)) test := by
  let L := G e p bin perm positive first q
  let hist : L.Site → ℕ := Sum.elim prior (fun _ => 0)
  let pay : L.Site → ℕ := Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)
  let newHist := nextPrior e p bin perm positive first q prior
  let newPay := nextPayload e p bin perm positive first q payload
  apply localRecords_of_singletons L ex hist pay newHist newPay
  intro v
  let M := localRecords L ex hist pay (fun u => u = v)
  have one : 1 ≤ M := one_le_siteRecords L ex hist pay v
  let rows := tieRows L (gathered e p bin perm positive first q v) v
  have row : rows ≤ M := tieRows_le L ex hist pay _ v
  have hrow := Nat.mul_le_mul_left 1100 row
  have hstatic := Nat.mul_le_mul_left (templateBound e) one
  rw [Nat.mul_one] at hstatic
  have hswap := exchange_site_records L ex hist pay newHist newPay v
  change _ + boxCost ex (hist v) (pay v) = M + boxCost ex (newHist v) (newPay v) at hswap
  change _ ≤ loadMultiplier e * M
  rw [loadMultiplier,Nat.add_mul,Nat.add_mul,Nat.add_mul,one_mul,Nat.add_mul,one_mul]
  rcases v with old | ⟨a,v⟩
  · cases ex with
    | false =>
      change _ + (prior old + 1) = M + (prior old + 1100*rows + 1) at hswap
      omega
    | true =>
      have hs : incidentWidth p.layout old + portWidth p.layout old ≤ M :=
        oldSlab_le e p bin perm positive first q hist pay old
      change _ + (prior old + (1+payload old)) =
        M + ((prior old+1100*rows)+(1+(payload old+(incidentWidth p.layout old+portWidth p.layout old)))) at hswap
      omega
  · have hs := staticLoad_le e first v
    cases ex with
    | false =>
      change _ + 1 = M + (staticLoad e first v+1100*rows+1) at hswap
      omega
    | true =>
      have ht := BankCharges.tile_le e p bin perm positive first q true prior payload
        (fun u => u = (.inr ⟨a,v⟩ : L.Site))
      have hv : sparse e v + volume e (blocks p.layout bin perm m a) (q a).val v ≤ BankCharges.bound e * M := by
        let site : L.Site := .inr ⟨a,v⟩
        let f := BankCharges.charge e p bin perm positive first q true
        have h := Finset.single_le_sum (fun z _ => Nat.zero_le (if z = site then f z else 0)) (Finset.mem_univ site)
        exact (by simpa only [testedWidth,ite_true] using h : f site ≤ testedWidth f (fun z => z = site)).trans ht
      change _ + (0+(1+bankUses e (blocks p.layout bin perm m a) (q a).val v)) =
        M + ((staticLoad e first v+1100*rows)+(1+volume e (blocks p.layout bin perm m a) (q a).val v)) at hswap
      omega

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellDirectoryObservationLedger

/-! # The observation ledger of the merged cell directory

The actual private box sweeps concatenate the ordered observations of every site
in the cell. Relocating a site's box ordinals preserves these observations. Once the
merged checker passes, each externally supplied gadget count is therefore exactly
the sum of the individual site ID frequencies.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open DiagonalTallyMaterialize

variable {ι : Type*}

/-- The occurrences of the merged private directory, in their actual sweep order.
Each site's rows are interpreted against the same final box table. -/
theorem Directory.mergeSites_occurrences (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) :
    (Directory.mergeSites sites tables rows reports).occurrences =
      sites.flatMap (fun i => (⟨sites.flatMap tables,rows i,[]⟩ : Directory).occurrences) := by
  unfold mergeSites occurrences
  simp only [List.flatMap_assoc]

/-- Rebased records retain their site-local observation sequence on the actual
physical bank, including the choice of a zero-valued gadget ID. -/
theorem Directory.observations_rebased (D : Directory) (merged : List (List Factor)) (offset : ℕ)
    (bank : ℕ → Bool) (fit : ∀ r ∈ D.records, r.BoxRefFits D.boxes.length)
    (get : ∀ i < D.boxes.length, merged.getD (offset+i) [] = D.boxes.getD i []) :
    (D.rebaseBoxes merged offset).observations bank = D.observations bank := by
  unfold observations
  rw [← Directory.blocks_visits,← D.blocks_visits,D.blocks_rebaseBoxes_of_getD merged offset fit get]

private theorem observe_flatMap (sites : List ι) (localDir : ι → Directory) (bank : ℕ → Bool)
    (obs : ι → List (Bool × Option ℕ))
    (read : ∀ i ∈ sites, (localDir i).observations bank = some (obs i)) :
    (sites.flatMap (fun i => (localDir i).occurrences)).mapM
        (fun o => o.factor.observe bank o.offset o.copy) = some (sites.flatMap obs) := by
  induction sites with
  | nil => rfl
  | cons i xs ih =>
    have head := read i (by simp)
    have tail := ih (fun j hj => read j (by simp [hj]))
    change (localDir i).occurrences.mapM _ = some (obs i) at head
    simp [List.flatMap_cons,List.mapM_append,head,tail]

/-- The merged checker reads the original site observations once each, in the
stable site ordering used to place its box references. -/
theorem Directory.mergeSites_observations (sites : List ι) (source : ι → Directory) (offset : ι → ℕ)
    (reports : List (List ℕ)) (bank : ℕ → Bool) (obs : ι → List (Bool × Option ℕ))
    (fit : ∀ i ∈ sites, ∀ r ∈ (source i).records, r.BoxRefFits (source i).boxes.length)
    (get : ∀ i ∈ sites, ∀ k < (source i).boxes.length,
      (sites.flatMap fun j => (source j).boxes).getD (offset i+k) [] = (source i).boxes.getD k [])
    (read : ∀ i ∈ sites, (source i).observations bank = some (obs i)) :
    let tables := fun i => (source i).boxes
    let rows := fun i => (source i).records.map (Record.rebaseBox (offset i))
    (mergeSites sites tables rows reports).observations bank = some (sites.flatMap obs) := by
  intro tables rows
  unfold observations
  rw [mergeSites_occurrences]
  apply observe_flatMap
  intro i hi
  exact ((source i).observations_rebased _ (offset i) bank (fit i hi) (get i hi)).trans (read i hi)

/-- Count one fixed gadget ID in the concatenated observations of a complete cell. -/
theorem count_site_ids (sites : List ι) (obs : ι → List (Bool × Option ℕ)) (g : ℕ) :
    ((sites.flatMap obs).filterMap Prod.snd).count g =
      (sites.map fun i => ((obs i).filterMap Prod.snd).count g).sum := by
  induction sites with
  | nil => rfl
  | cons i xs ih => simp [List.flatMap_cons,List.filterMap_append,ih]

/-- Every physical count operand for a passing merged private call contains the
total ID frequency of its original sites. The statement reads actual reported bits. -/
theorem merged_countOperand_pair (D : Directory) (bank : ℕ → Bool) (sites : List ι)
    (obs : ι → List (Bool × Option ℕ)) (read : D.observations bank = some (sites.flatMap obs))
    (pass : D.weight bank ≠ 0) (h zeroAddr refAddr : ℕ) (g : Fin D.reportedCounts.length) :
    (countOperand h zeroAddr refAddr D bank g).pair =
      (h+g.val,(sites.map fun i => ((obs i).filterMap Prod.snd).count g.val).sum) := by
  obtain ⟨seen,es,eq⟩ := countOperands_of_passing h zeroAddr refAddr D bank pass
  obtain rfl := Option.some.inj (es.symm.trans read)
  rw [eq,count_site_ids]

end CellSparse

end BorderVNP
end Computability
end OAI

end
