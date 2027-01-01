module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0099
public import OAI.Computability.BorderVNP.PlaneProof.S0170
public import OAI.Computability.BorderVNP.PlaneProof.S0095
public import OAI.Computability.BorderVNP.PlaneProof.S0109
public import OAI.Computability.BorderVNP.PlaneProof.S0118
public import OAI.Computability.BorderVNP.PlaneProof.S0143
public import OAI.Computability.BorderVNP.PlaneProof.S0089
public import OAI.Computability.BorderVNP.PlaneProof.S0047
public import OAI.Computability.BorderVNP.PlaneProof.S0162
public import OAI.Computability.BorderVNP.PlaneProof.S0152

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAMPhysical

/-!
# A fixed native reader for every padded residue matrix entry

The advised circuit takes exactly the received binary pins and the team's
unsigned multiplicities. It supplies its own validity tests, offset additions
and field arithmetic. Advice is chosen before any of these inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM RoutingISA ResiduePins ResidueBox ResidueIndex ResidueFourier
open ResidueEntryInput ResidueEntryBudget ResidueEntryField Diagonal ExactQuantumFactoring
open scoped BigOperators Classical

variable {h p idx D d w m pin tally : ℕ} {ι J E K : Type*} [Fintype ι] [Fintype J]
  [Field E] [Field K] [Fintype K] [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- Boolean gates for the padded-pin guards, exponent offset, bit wiring and
the shared field verifier together. All charged dimensions are word lengths
or field-basis ranks, never the cardinality of the matrix index set. -/
def boardBudget (h idx D m pin namedBits fieldGates : ℕ) : ℕ :=
  fieldGates + namedBits * (100*(idx+m+Nat.clog 2 D+1)) + 2*((h+3)*(100*pin+25)) + 2

set_option maxHeartbeats 2000000 in
/-- Count of the actual native accepting paths on two external pin strings and the
serialized natural-valued team subtotals. The right side vanishes for any rejected
pin. A single choice of the polynomial-size advised circuit covers all inputs,
initial scratch and admissible memory placements. -/
theorem exists_physical_entry (BE : Module.Basis (Fin D) (ZMod p) E)
    (BK : Module.Basis (Fin d) (ZMod p) K) (φ : E →ₐ[ZMod p] K)
    (hp : p < 2^w) (q H width s : ℕ) (hq : 0 < q) (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin)
    (hidx : 2*H*q+3*H+q+width+1 < 2^idx) (g : ι → MvPolynomial (Option (Fin h)) E)
    (hdeg : width = (q-1) * ∑ t, (g t).totalDegree) (hfield : width < Fintype.card Kˣ)
    (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    let b := Nat.clog 2 p
    let G := Guess (Fin h) d w b
    let P := Board.Physical h pin tally J
    let I := Input (Fin h) idx D J m d w b
    let h' := Fintype.card (Option (Fin h))
    let dag := gadgetBudget (Fintype.card ι) h' s (q-1).size (Fintype.card Kˣ-1).size idx (Fintype.card J) m
    let T := jointBudget h' idx D d w (Fintype.card J) m dag
    ∃ k ≤ boardBudget h idx D m pin (Fintype.card I) T,
      ∃ C : BooleanTranscript.Circuit (Fin (Fintype.card (P ⊕ G))) k,
        ∀ (W : ℕ) (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8)
          (base advice : ℕ) (state : Bank W) (mem : Memory W),
        gateBase base (Fintype.card P) (Fintype.card G) + k ≤ advice → advice+3*k < 2^W →
        ∀ (row col : Fin ((h+2)*pin) → Bool) (μ : Fin h →₀ ℕ) (δ : J → ℕ),
          Fits H (parameterShift μ) → (∀ i, μ i < 2^tally) →
          (∀ l, δ l < 2^m) → (∀ l, δ l < 2^tally) →
          let codec := boxPinCodec h hβ hH
          let raw := Board.physicalInput (tally := tally) row col μ δ
          (Nat.card (typedPaths (G := G) pub mac base advice C raw state mem) : ZMod p) =
            (codec.decode row).elim 0 fun i => (codec.decode col).elim 0 fun j =>
              weights BE H q hq g (.id E) (parameterShift μ) (∏ l, gadgets l ^ δ l) i j := by
  intro b G P I h' dag T
  obtain ⟨N,hn,hcount⟩ := ResidueEntryVerifier.exists_reader_network (idx := idx) (m := m) BE BK φ hp q H width s
    hq hidx g hdeg hfield hg gadgets
  let A : BooleanNetwork (Fintype.card (P ⊕ G)) 1 := Board.guarded H N
  let C := Transcript.circuit A 0
  refine ⟨A.net.count,?_,C,?_⟩
  · have hb : N.net.count ≤ T := hn
    exact (Board.guarded_count H N).trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right hb _) _) _)
  intro W pub mac base advice state mem hspace hlim row col μ δ hm hu hd ht codec raw
  have hc := typed_count (Q := P) (G := G) pub mac base advice C raw state mem ⟨hspace,hlim⟩
  have cc := congrArg (fun z : ℤ => (z : ZMod p)) hc
  push_cast at cc
  refine cc.trans ?_
  simp only [C, Transcript.circuit_eval]
  have valueAt (y : G → Bool) := Board.guarded_eval hβ hH N row col μ δ hu ht y
  have val' (y : G → Bool) :
      A.eval (Sum.elim raw y ∘ (Fintype.equivFin (P ⊕ G)).symm) 0 =
      (codec.decode row).elim false fun i => (codec.decode col).elim false fun j =>
        N.eval (number (Sum.elim (encodeQuery idx H m i.2.val (parameterShift μ) j.2.val i.1 j.1 δ) y)) 0 := valueAt y
  simp_rw [val']
  cases er : codec.decode row with
  | none => simp
  | some i =>
    cases ec : codec.decode col with
    | none => simp
    | some j =>
      simp only [Option.elim_some]
      refine Eq.trans ?_ (hcount i j (parameterShift μ) hm δ hd)
      exact Finset.sum_congr (Finset.ext (fun _ => by simp)) (fun _ _ => rfl)

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzSubdivisionRecords

/-!
# The exact record accounting of wire subdivision

At each old box its payload, port intervals and the original cable end records
are retained. An inserted equality site adds precisely one box and two ends of
the width of its cable. This formula applies to both public and expanded counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open BorderVNP.Crossing BorderVNP.Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}

/-- Exact public and expanded counts at arbitrary tested sites after equality subdivision. -/
theorem subdivision_records_eq (N : Network D P bits) (routes : Network.WireRoutes N)
    (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : (N.subdivide routes).Site → Prop) :
    localRecords (N.subdivide routes) expanded (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun _ => 0)) test =
      localRecords N expanded prior payload (fun v => test (.inl v)) +
        ∑ e : N.Edge, ∑ j : Fin (routes.interior e), if test (.inr ⟨e,j⟩) then
          1+2*recordCost expanded (N.width e) else 0 := by
  let endCost (e : N.Edge) := recordCost expanded (N.width e)
  let eqCount (e : N.Edge) (j : Fin (routes.interior e)) :=
    if test (.inr ⟨e,j⟩) then 1 else 0
  let ends (e : N.Edge) (j : Fin (routes.interior e)) :=
    if test (.inr ⟨e,j⟩) then endCost e else 0
  have hs (e : N.Edge) : (∑ j : Fin (routes.interior e+1),
      if test ((N.subdivide routes).src ⟨e,j⟩) then endCost e else 0) =
      (if test (.inl (N.src e)) then endCost e else 0) + ∑ j, ends e j := by
    rw [Fin.sum_univ_succ]; rfl
  have hd (e : N.Edge) : (∑ j : Fin (routes.interior e+1),
      if test ((N.subdivide routes).dst ⟨e,j⟩) then endCost e else 0) =
      (∑ j, ends e j) + (if test (.inl (N.dst e)) then endCost e else 0) := by
    rw [Fin.sum_univ_castSucc]
    simp [Network.subdivide,ends]
  have hbox :
      testedWidth (fun v : (N.subdivide routes).Site =>
        boxCost expanded (Sum.elim prior (fun _ => 0) v) (Sum.elim payload (fun _ => 0) v)) test =
      testedWidth (fun v : N.Site => boxCost expanded (prior v) (payload v)) (fun v => test (.inl v)) +
        ∑ e, ∑ j, eqCount e j := by
    unfold testedWidth
    erw [Fintype.sum_sum_type]
    congr 1
    rw [Fintype.sum_sigma]
    simp [eqCount,boxCost,recordCost]
  have hsrc : testedWidth (fun f => recordCost expanded ((N.subdivide routes).width f))
      (fun f => test ((N.subdivide routes).src f)) =
      testedWidth (fun e => endCost e) (fun e => test (.inl (N.src e))) + ∑ e, ∑ j, ends e j := by
    unfold testedWidth
    erw [Fintype.sum_sigma]
    change (∑ e, ∑ j, if test ((N.subdivide routes).src ⟨e,j⟩) then endCost e else 0) = _
    simp_rw [hs]; rw [sum_add_distrib]
  have hdst : testedWidth (fun f => recordCost expanded ((N.subdivide routes).width f))
      (fun f => test ((N.subdivide routes).dst f)) =
      (∑ e, ∑ j, ends e j) + testedWidth (fun e => endCost e) (fun e => test (.inl (N.dst e))) := by
    unfold testedWidth
    erw [Fintype.sum_sigma]
    change (∑ e, ∑ j, if test ((N.subdivide routes).dst ⟨e,j⟩) then endCost e else 0) = _
    simp_rw [hd]; rw [sum_add_distrib]
  have hlocal (e : N.Edge) (j : Fin (routes.interior e)) :
      (if test (.inr ⟨e,j⟩) then 1+2*recordCost expanded (N.width e) else 0) =
      eqCount e j + (ends e j + ends e j) := by
    by_cases h : test (.inr ⟨e,j⟩) <;> simp [eqCount,ends,endCost,h,two_mul]
  unfold localRecords
  rw [hbox,hsrc,hdst]
  simp_rw [hlocal,sum_add_distrib]
  change _ = _ + _
  dsimp only [endCost,Network.subdivide]
  omega

/-- The distinguished center is itself the selected representative of its base-tile address. -/
theorem baseTile_origin : Frame.toBaseTile UpperHalfPlane.I = 1 := by
  let o := UpperHalfPlane.I
  have hd : o ∈ dirichlet 1 := fun u => (dist_self o).le.trans dist_nonneg
  have hm : o ∈ planeTile 0 := by
    refine ⟨hd,?_⟩
    intro u hu
    have hh := hu u
    rw [dist_self] at hh
    have h := dist_eq_zero.mp (le_antisymm hh dist_nonneg)
    rw [h]
  have h1 : gammaSL 1 1 • o ∈ planeTile 0 := by simpa using hm
  exact (existsUnique_mem_planeTile 0 o).unique (Frame.toBaseTile_mem _) h1

variable {I : Type*} [Fintype I] {d : ℕ} {L h : ℝ} {R : Type*} {p : Pack D P bits R}

namespace SiteRoutes

omit [Fintype P] in
/-- Site representatives reconstruct the original deck address, including at the base site. -/
theorem address_site (r : SiteRoutes p I d L) (v : p.layout.Site) :
    productAddress d (r.site v) = reduceMove d (r.origin v) := by
  rw [site,productAddress_translate]
  have h1 : productAddress d (productProjection (d+1) (productOrigin I)) = 1 := by
    funext i
    change (↑(Frame.toBaseTile UpperHalfPlane.I)⁻¹ : Deck (d+1)) = 1
    simp [baseTile_origin]
  rw [h1,mul_one]

omit [Fintype P] in
/-- Each inserted equality site is the end of its preceding charged hop. -/
theorem physical_equality (r : SiteRoutes p I d L) {e : p.layout.Edge} (he : r.active e)
    (j : Fin ((r.routes h).interior e)) :
    r.physical h (.inr ⟨e,j⟩) =
      productProjection (d+1) (translatePoint (r.origin (p.layout.src e))
        (hopPosition (r.step e he,⟨j.val,r.hop_index he j.castSucc⟩) 1)) := by
  simp only [physical,Sum.elim_inr,he,reduceDIte,hopPosition]

end SiteRoutes
end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTaggedStep

/-! # Conditioned input entries on the very same step as the physical pack geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Packing PlacedStep
open scoped BigOperators Classical

variable {D b m : ℕ} {P : Type} {bits : P → ℕ} {Team Param Gadget E : Type*}
    [Fintype Team] [Fintype Param]

/-- The conditioned table and its original power words, on a prescribed
public network. The choice of the underlying network is external to the
private entries and is fixed by the adaptive geometry. -/
structure Tracked (Team Param Gadget : Type*) [Fintype Team] [Fintype Param] (b : ℕ)
    (N : Network D P bits) where
  /-- The passing or rejection record and scalar counts at every local input. -/
  tags : N.Tables (Entry Param Gadget)
  /-- Individual original power positions remain available at their owning boxes. -/
  words : PowerWords Team Param Gadget b N tags

namespace Tracked

variable {N : Network D P bits}

private theorem univ_eq {X : Type*} (f g : Fintype X) :
    @Finset.univ X f = @Finset.univ X g :=
  congrArg (@Fintype.elems X) (Subsingleton.elim f g)

/-- A conditioned public pack interpreted over its true parameter ring. -/
noncomputable def valued [CommSemiring E] (values : Gadget → E)
    (t : Tracked Team Param Gadget b N) : Pack D P bits (MvPolynomial Param E) :=
  ⟨N, fun v z x => interpret values (t.tags v z x)⟩

variable {k : ℕ} {I : Type} [Fintype I] {B : Type} [Fintype B] {l l' : ℕ}
    [Field E] [NeZero D] (e : PaidIdentity E D m) (position : e.Entry → Gadget)
    {child : Fin k → PlacedPack D P bits E I l} (step : PlacedStep m B l' child)
    (input : ∀ i, Tracked Team Param Gadget b (child i).pack.layout)

/-- The same move, permuted bins, selected prefixes and profile choices as
the given physical step, now evaluating the conditioned private tables. -/
noncomputable def output (q : step.Index e) :
    Tracked (Fin k × Team) Param Gadget b (step.result e q).pack.layout := by
  let src := parallelPacks (fun i => (⟨(child i).pack.layout,(input i).tags⟩ :
    Pack D P bits (Entry Param Gadget)))
  let w := PowerWords.parallel (fun i => (input i).tags) (fun i => (input i).words)
  exact ⟨(roundTags src step.bin step.perm e position step.positive (0,false) q).table,
    roundWords src step.bin step.perm e position step.positive (0,false) w q⟩

set_option maxHeartbeats 1500000 in
/-- Each attained histogram gets exactly its mathematical weight after
conditioning. In particular the admissible histogram indices do not depend
on the private factors, the live pin, or the scalar values they read. -/
theorem sum_output (values : Gadget → E) (lookup : ∀ i, values (position i) = e.entry i)
    (x : Ports fun z : Fin k × P => bits z.2) :
    (∏ i, ((input i).valued values).tensor (fun p => x (i,p))) =
      ∑ q : step.Index e, ((output e position step input q).valued values).tensor x := by
  let src := parallelPacks (fun i => (⟨(child i).pack.layout,(input i).tags⟩ :
    Pack D P bits (Entry Param Gadget)))
  refine (Network.parallel_value (fun i => (child i).pack.layout)
    (fun i v z y => interpret values ((input i).tags v z y)) x).symm.trans ?_
  refine (roundTags_sum src step.bin step.perm e position step.positive (0,false) values lookup x).trans ?_
  apply Finset.sum_congr _ (fun _ _ => rfl)
  exact univ_eq _ _

end Tracked
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPlacedMeasurements

/-!
# Measured inputs to a physical shortening node

A verified motion contributes its bin mean, matching guarantee, midpoint
tile names, and measured deviation. These data give the two recurrence
rows with the actual arithmetic average and maximum over the node's own
children. All these hypotheses concern the motion and the original wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PlacedStep

open Crossing Cover CombiningStep Epoch SeedIntervals Packing Finset
open scoped Classical

variable {D m d d' k : ℕ} [NeZero D] {K : Type*} [Field K] {I : Type} [Fintype I]
    {P B : Type} {bits : P → ℕ} [Fintype B] {child : Fin k → PlacedPack D P bits K I d}

/-- The largest midpoint concentration among the actual children. -/
noncomputable def childMaximum (child : Fin k → PlacedPack D P bits K I d) (hk : 0 < k) : ℝ :=
  univ.sup' ⟨⟨0,hk⟩,mem_univ _⟩ fun i => (child i).concentration

/-- Measurements and exact geometric identifications for the publicly
chosen motions, before sorting or inserting any profile. -/
structure Measurements (s : PlacedStep m B d' child) (hk : 0 < k) (h ν u v : ℝ) where
  /-- Actual integer-count bin means, including the uniform deck shift. -/
  mean : ((I → Deck (d'+1)) × B) → ℝ
  /-- Chosen midpoints of the moved input cables, used for address lookup. -/
  oldMid : (parallelPacks fun i => (child i).pack).layout.Edge → SurfaceHost I (d'+1)
  /-- Public address of each moved cable when it participates in the matching. -/
  addr : (parallelPacks fun i => (child i).pack).layout.Edge → ((I → Deck (d'+1)) × B)
  /-- The selected motions preserve all width-weighted distances cable by cable. -/
  keeps : s.KeepsLength
  /-- Endpoint lifts in the selected bins fit the canonical chart. -/
  fits : s.placed.fits _ s.bin s.perm s.positive h ν
  /-- The midpoint tag agrees with the actual address and is within half the cable length. -/
  midpoint : ∀ c a, s.bin c = some a → addr c = a ∧ a.1 = productTileName d' (oldMid c) ∧
    dist (oldMid c) (s.placed.old ((parallelPacks fun i => (child i).pack).layout.src c)) ≤
    dist (s.placed.old ((parallelPacks fun i => (child i).pack).layout.src c))
      (s.placed.old ((parallelPacks fun i => (child i).pack).layout.dst c)) / 2
  /-- A seed and its signed direction permutations retain the same center tile. -/
  center : ∀ a, (s.perm 0 a).1 = productTileName d' (s.placed.project a (s.placed.chart a).center)
  /-- The true motion mean covers at least half of the input's average length. -/
  half : (s.placed.input _ s.bin s.perm / k) / 2 ≤ matchedLength s.perm
    (fun a => 2*(s.placed.chart a).radius) mean
  /-- The exact tile marginal and minimum segment length bound the mean norm. -/
  norm : Real.sqrt (Fintype.card (I → Deck (d'+1))) * Real.sqrt (binEnergy mean) ≤
    u * (s.placed.input _ s.bin s.perm / k)
  /-- Equation (6.2) for the publicly chosen motions of these children. -/
  deviation : Real.sqrt (Fintype.card (I → Deck (d'+1))) *
    Real.sqrt (binEnergy fun a => count (parallelPacks fun i => (child i).pack).layout s.bin a / k - mean a) ≤
      v * childMaximum child hk / Real.sqrt k

/-- A stage coefficient chosen before the quotient levels, the fan-in, the
child states and all their histograms. -/
def Calibration (e : PaidIdentity K D m) (I B : Type) [Fintype I] [Fintype B] (h ν u v C : ℝ) : Prop :=
      ∀ {P : Type} {bits : P → ℕ} {d d' k : ℕ} (hk : 0 < k)
      (child : Fin k → PlacedPack D P bits K I d) (s : PlacedStep m B d' child),
      Measurements s hk h ν u v → ∀ (V : ℝ), (Fintype.card (I → Deck (d'+1)) : ℝ) ≤ V →
      ∀ q : s.Index e,
      let W := (∑ i, (child i).length) / k
      let X := childMaximum child hk
      (s.result e q).length / k ≤ max 0 (1-(ν/2)/2) * W + C * (Real.sqrt k)⁻¹ * X + C * V ∧
      (s.result e q).concentration / k ≤ C * (W + (Real.sqrt k)⁻¹ * X)

/-- The two exact recurrence rows for measured physical nodes, with the
saving and scale chosen before the relative bins and before all levels. -/
theorem measured_rows (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ (B : Type) [Fintype B]
      (u v : ℝ), 0 ≤ u → 0 ≤ v → ∃ C : ℝ, 0 ≤ C ∧
      Calibration e I B h ν u v C := by
  obtain ⟨ν,hν,h,hh,uniform⟩ := physical_rows (I := I) e hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro B _ u v hu hv
  obtain ⟨C,hC,bound⟩ := uniform (B := B) u v hu hv
  refine ⟨C,hC,?_⟩
  intro P bits d d' k hk child s data V hV q W X
  let z : Fin k := ⟨0,hk⟩
  have hX : 0 ≤ childMaximum child hk := by
    unfold childMaximum
    exact (PlacedPack.nonneg (child z)).2.trans
      (Finset.le_sup' (s := (Finset.univ : Finset (Fin k))) (fun i => (child i).concentration) (mem_univ z))
  have h := bound d' k hk _ s.bin s.perm s.positive s.placed data.fits
    data.oldMid data.addr data.midpoint data.center data.mean _ V hX hV data.half data.norm data.deviation q
  rw [s.input_length data.keeps] at h
  exact h

end Shortening.PlacedStep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenFramedPlacement

/-!
# A common pack motion acts on actual framed segment endpoints

A catalogued oriented cable has one midpoint frame in each factor, chosen
from its tangent direction, and one lift of its tile name. A pack sample
permutes the factors, applies the sampled Hecke words and then translates
by the sampled deck name. The geometry uses the same quotient frames and
relative chart as the bin probabilities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover BorderVNP.Cover.Frame Epoch Hecke Set UpperHalfPlane
open scoped Classical Matrix

variable {I : Type*} [Fintype I] {n d : ℕ}

/-- The component speeds of an oriented segment type. -/
noncomputable def speed (s : Catalog.SegmentType I) (i : I) : ℝ := ‖s.direction i‖

/-- The actual pre-motion frame for the endpoint chart, including its input tile lift. -/
noncomputable def sourceFrame (s : Catalog.SegmentType I) (b : I → gamma 1) (p : Equiv.Perm I) (i : I) : SL :=
  gammaSL 1 (b (p i)) * frameOfTangent (s.center (p i)) (s.direction (p i))

/-- The componentwise group elements of a single sampled Hecke word tuple. -/
noncomputable def wordMatrix (w : ProductSample (lattice 1) elliptic I n) (i : I) : SL :=
  Hecke.motion (step (lattice 1) elliptic) (w i).1.val (w i).2

omit [Fintype I] in
/-- All component words are cleared at the same depth, including the shorter words. -/
theorem wordMatrix_clears (w : ProductSample (lattice 1) elliptic I n) (i : I) :
    Clears (wordMatrix w i) n := (clears_motion _ _).mono (Nat.le_of_lt_succ (w i).1.isLt)

/-- Center tile before post-translation, using exactly the carry of the moved frame. -/
noncomputable def movedCarry (s : Catalog.SegmentType I) (b : I → gamma 1) (p : Equiv.Perm I)
    (w : ProductSample (lattice 1) elliptic I n) (i : I) : Deck d :=
  (frameCarry (wordMatrix w i * sourceFrame s b p i) : Deck d)

/-- The charted midpoint and direction used by the actual pack-sample bin test. -/
noncomputable def configuration (s : Catalog.SegmentType I) (b : I → gamma 1)
    (p : Equiv.Perm I) (w : ProductSample (lattice 1) elliptic I n) :
    HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) :=
  segmentChart (speed s) p (productPoint (lattice 1) elliptic n (sourceFrame s b p) w)

/-- All represented centers lie in the product of the closed base Dirichlet tiles. -/
def window (I : Type*) : Set (HyperbolicHost I) := {x | ∀ i, x i ∈ dirichlet 1}

/-- The tie-resolved position window for relative frames, with boundary representatives
assigned before classifying cables by tile. -/
def relativeWindow (I : Type*) : Set (HyperbolicHost I) := {x | ∀ i, x i ∈ planeTile 0}

omit [Fintype I] in
/-- The Borel relative window lies in the common compact Dirichlet window. -/
theorem relativeWindow_subset : relativeWindow I ⊆ window I := fun _ hx i => (hx i).1

omit [Fintype I] in
/-- The common center window is compact. -/
theorem window_compact : IsCompact (window I) := by
  have hc := isCompact_univ_pi (fun _ : I => dirichlet_compact 1)
  convert hc.image (PiLp.continuous_toLp 2 (fun _ : I => ℍ)) using 1
  ext x
  constructor
  · intro hx
    exact ⟨WithLp.ofLp x,fun i _ => hx i,rfl⟩
  · rintro ⟨v,hv,rfl⟩ i
    exact hv i (mem_univ i)

/-- The actual center lies in the exact position tile in every factor. -/
theorem configuration_center (s : Catalog.SegmentType I) (b : I → gamma 1)
    (p : Equiv.Perm I) (w : ProductSample (lattice 1) elliptic I n) (i : I) :
    (configuration s b p w).1 i ∈ planeTile 0 :=
  relativeFrame_mem (wordMatrix w i * sourceFrame s b p i)

/-- The relative direction tested by the bins has exactly unit product norm. -/
theorem configuration_unit (s : Catalog.SegmentType I) (b : I → gamma 1)
    (p : Equiv.Perm I) (w : ProductSample (lattice 1) elliptic I n) :
    ‖(configuration s b p w).2‖ = 1 := by
  have he (i : I) : ‖(configuration s b p w).2 i‖ = ‖s.direction (p i)‖ := by
    change ‖‖s.direction (p i)‖ • ((positionAngle _).2 : ℂ)‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),Circle.norm_coe,mul_one]
  have eq : ‖(configuration s b p w).2‖^2 = ‖s.direction‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp_rw [he]
    exact Equiv.sum_comp p (fun j => ‖s.direction j‖^2)
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq).trans s.unit

omit [Fintype I] in
/-- The product of a deck post-translation and a sampled word is a valid surface motion. -/
theorem sample_clears (s : PackSample (lattice 1) elliptic I d n) (i : I) :
    Clears (gammaSL 1 (s.2.2 i).out * wordMatrix s.2.1 i) n := by
  simpa using (clears_lattice 1 (g := gammaSL 1 (s.2.2 i).out) ⟨_,rfl⟩).mul (wordMatrix_clears s.2.1 i)

/-- Apply the full sample, including its factor permutation and left post-translation,
to one point. The same function acts on every site of a pack. -/
noncomputable def sampleMove (s : PackSample (lattice 1) elliptic I d n) :
    SurfaceHost I (d+2*n) → SurfaceHost I d := productMotion d s.1 (sample_clears s)

omit [Fintype I] in
/-- Direct image on lifts before relative normalization, for use on retained sites. -/
theorem sampleMove_projection (s : PackSample (lattice 1) elliptic I d n) (x : HyperbolicHost I) :
    sampleMove s (productProjection _ x) =
      productProjection d (translatePoint (fun i => (s.2.2 i).out) (Catalog.motion s.1 (wordMatrix s.2.1) x)) := by
  ext1 i
  change projectPoint d ((gammaSL 1 (s.2.2 i).out * wordMatrix s.2.1 i) • x (s.1 i)) = _
  rw [mul_smul]; rfl

private theorem project_equal_reps (a b : gamma 1) (e : (a : Deck d) = b) (x : ℍ) :
    projectPoint d (gammaSL 1 a • x) = projectPoint d (gammaSL 1 b • x) := by
  have h := QuotientGroup.eq.mp e
  have h' : b.val * a.val⁻¹ ∈ gamma d := (gammaNormal d).mem_comm h
  apply Quotient.sound
  refine ⟨⟨b.val*a.val⁻¹,h'⟩,?_⟩
  change gammaSL 1 (b*a⁻¹) • (gammaSL 1 a • x) = _
  rw [map_mul,map_inv,mul_smul,inv_smul_smul]

/-- The integral representative used for installing a canonical site at a sampled
absolute tile. -/
noncomputable def deckRep (t : I → Deck d) (i : I) : gamma 1 := (t i).out

/-- Both signs of the whole moved geodesic are reconstructed by the actual relative
chart and a *single* absolute tile shift. This equality also holds at intermediate times. -/
theorem projects_line (s : Catalog.SegmentType I) (b : I → gamma 1)
    (sample : PackSample (lattice 1) elliptic I d n) (t : ℝ) :
    let conf := configuration s b sample.1 sample.2.1
    let tile := shiftedAddress sample.2.2 (movedCarry s b sample.1 sample.2.1)
    sampleMove sample (productProjection (d+2*n) (translatePoint b (shiftTo s.center (productLine s.direction t)))) =
      productProjection d (translatePoint (deckRep tile) (shiftTo conf.1 (productLine conf.2 t))) := by
  intro conf tile
  let p := sample.1
  let w := sample.2.1
  let f (i : I) := wordMatrix w i * sourceFrame s b p i
  let rel (i : I) := relativeFrame (f i)
  have hsrc := framePoint_ofTangent s.center s.direction t
  have hchart : framePoint (speed s ∘ p) rel t = shiftTo conf.1 (productLine conf.2 t) :=
    framePoint_chart _ (fun i => norm_nonneg _) rel t
  rw [← hsrc,← hchart]
  ext1 i
  let z := tangentLine 1 (t * speed s (p i))
  change projectPoint d ((gammaSL 1 (sample.2.2 i).out * wordMatrix w i) •
    (gammaSL 1 (b (p i)) • (frameOfTangent (s.center (p i)) (s.direction (p i)) • z))) =
    projectPoint d (gammaSL 1 (deckRep tile i) • (rel i • z))
  have eq : gammaSL 1 (frameCarry (f i)) * rel i = f i := carry_mul_relative _
  have he : (((sample.2.2 i).out * frameCarry (f i) : gamma 1) : Deck d) = deckRep tile i := by
    rw [QuotientGroup.mk_mul,QuotientGroup.out_eq']
    exact (QuotientGroup.out_eq' (tile i)).symm
  have rep := project_equal_reps _ _ he (rel i • z)
  calc
    _ = projectPoint d (gammaSL 1 (sample.2.2 i).out • (f i • z)) := by simp [f,sourceFrame,mul_smul]
    _ = projectPoint d (gammaSL 1 ((sample.2.2 i).out * frameCarry (f i)) • (rel i • z)) := by
      rw [map_mul,mul_smul (gammaSL 1 (sample.2.2 i).out) (gammaSL 1 (frameCarry (f i))) (rel i • z), ← mul_smul (gammaSL 1 (frameCarry (f i))) (rel i) z,eq]
    _ = _ := rep

end Shortening.Framed

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenCatalogStep

/-!
# Preparing the next shortening round

The site's finite-type data, segment lengths, frames, and minimum positive
length are chosen from the previous catalog and its finite motions and
canonical crossings. They work for every pack size, every deep quotient,
and every histogram, including paths on which earlier selectors are cut.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Catalog

open Crossing Cover Epoch CombiningStep Set
open scoped Classical

variable {I : Type*} [Fintype I] {D m : ℕ} [NeZero D] {K : Type*} [Field K]
variable {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A]

/-- Realization of the public finite motion and relative-bin table in a physical
combining step. Each old record and each new seed has its own tile address. -/
structure PublicPlacement (pat : Pattern I D) (initial : Finset (HyperbolicHost I))
    (p : Pack D P bits K) (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (d : ℕ) (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))) where
  /-- Index of the chosen motion of the copy containing the site. -/
  copyMotion : p.layout.Site → Fin pat.moves
  /-- A lift of the old site in its own copy's tile. -/
  oldLift : p.layout.Site → HyperbolicHost I
  /-- Extra post-motion deck translation of that copy. -/
  oldDeck : p.layout.Site → I → gamma 1
  /-- Every old site's relative position is already catalogued. -/
  oldType : ∀ v, normalize (oldLift v) ∈ initial
  /-- The public motion takes the old lifted site to the displayed quotient position. -/
  moved : ∀ v, g.old v = productProjection (d+1) (translatePoint (oldDeck v)
    (motion (pat.perm (copyMotion v)) (pat.matrix (copyMotion v)) (oldLift v)))
  /-- Relative seed address, after stripping the absolute tile index. -/
  code : A → Fin pat.bins
  /-- The lifted chart is the chart of the prepared relative seed address. -/
  chartEq : ∀ a, g.chart a = pat.chart (code a)
  /-- Absolute tile containing the seed representative. -/
  deck : A → I → gamma 1
  /-- Inserting sites uses exactly the specified deck shift and quotient projection. -/
  projects : ∀ a z, g.project a z = productProjection (d+1) (translatePoint (deck a) z)

/-- The successor catalog and its positive lower length cutoff hold uniformly
through every actual histogram branch. All data in the conclusion are chosen
before the quotient level, fan-in, site records and histogram counts. -/
theorem prepared_step (pat : Pattern I D) (initial : Finset (HyperbolicHost I)) (e : PaidIdentity K D m)
    (L h ν : ℝ) (hν : 0 ≤ ν) :
    ∃ R : ℝ, 0 ≤ R ∧ ∃ V : Set (SegmentType I), V.Finite ∧ ∃ μ : ℝ, 0 < μ ∧
      ∀ {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A]
        (p : Pack D P bits K) (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
        (positive : p.layout.Edge → Bool) (d : ℕ)
        (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))),
        PublicPlacement pat initial p bin perm d g →
        (∀ c, (bin c).isSome = true → dist (g.old (p.layout.src c)) (g.old (p.layout.dst c)) ≤ L) →
        g.fits p bin perm positive h ν → ∀ q : Counts e p bin perm,
        let out := physical p bin perm e positive q
        let z := g.postSites p bin perm e positive q
        (∀ v : out.Site, relative d (z v) ∈ pat.nextSites e initial) ∧
        ∀ c : out.Edge, postMask p bin perm e positive q c = true →
          dist (z (out.src c)) (z (out.dst c)) ≤ R ∧
          (z (out.src c) ≠ z (out.dst c) → μ ≤ dist (z (out.src c)) (z (out.dst c)) ∧
            ∃ v ∈ V, Realizes (z (out.src c)) (z (out.dst c)) v.ends) := by
  obtain ⟨R,hR,wire⟩ := uniform_wire_length e pat L (ν/4*h)
  obtain ⟨V,hV,seg⟩ := finite_segments (pat.nextSites e initial).finite_toSet R
  obtain ⟨μ,hμ,hmin⟩ := minimum_length hV
  refine ⟨R,hR,V,hV,μ,hμ,?_⟩
  intro P bits A _ p bin perm positive d g data oldLen fits q out z
  have sites := actual_sites e p bin perm positive d pat initial g q data.copyMotion data.oldLift
    data.oldDeck data.oldType data.moved data.code data.chartEq data.deck data.projects
  have lengths := wire p bin perm positive g q data.code data.chartEq oldLen (fun a u =>
    (fits.2 a u).trans (mul_le_mul_of_nonneg_left (fits.1 a).2 (by positivity)))
  refine ⟨sites,?_⟩
  intro c hc
  have hlen := lengths c hc
  refine ⟨hlen,?_⟩
  intro hne
  obtain ⟨v,hv,hxy⟩ := seg d _ _ (sites (out.src c)) (sites (out.dst c)) hne hlen
  exact ⟨hmin d _ _ v hv hxy,v,hv,hxy⟩

end Shortening.Catalog

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenRetable

/-! # Replaying a public geometric step after specialization

A placed pack has quotient coordinates, charged wires and midpoints that
are independent of its scalar tables. The fixed geometric program can
choose its moves on reference-field packs and the finite field can use
those very choices on the same public layouts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 2000000

namespace Shortening

open Crossing Epoch CombiningStep
open scoped Classical

variable {D d next k m : ℕ} {P I B : Type} [Fintype I] [Fintype B] {bits : P → ℕ}
variable {K E : Type*}

/-- Give a publicly placed pack new scalar tables on its existing layout. -/
def PlacedPack.retable (p : PlacedPack D P bits K I d) (t : p.pack.layout.Tables E) :
    PlacedPack D P bits E I d where
  pack := ⟨p.pack.layout,t⟩
  site := p.site
  charged := p.charged
  midpoint := p.midpoint

variable [Field K] [Field E] [NeZero D] {child : Fin k → PlacedPack D P bits K I d}
variable (step : PlacedStep m B next child) (t : ∀ i, (child i).pack.layout.Tables E)

/-- Retain the chosen bin, permutation, orientation and quotient charts on
every old wire, including the selected lifts at both ends of each seed. -/
noncomputable def PlacedStep.retable : PlacedStep m B next (fun i => (child i).retable (t i)) where
  bin := step.bin
  perm := step.perm
  positive := step.positive
  placed := ⟨step.placed.old,step.placed.chart,step.placed.project,step.placed.lift,
    step.placed.nonexpanding,step.placed.projects,step.placed.bin_length,step.placed.invariant⟩

variable (e : PaidIdentity K D m) (y : e.Entry → E)
variable (hy : ∀ f : MvPolynomial e.Entry ℤ,
  MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
    MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)

/-- A reduction keeps the entire original geometric output on each attained
histogram. Only the scalar tables are replaced. -/
theorem PlacedStep.retable_result (q : step.Index e) :
    (step.retable t).result (e.specialize y hy) q =
      (step.result e q).retable ((step.retable t).result (e.specialize y hy) q).pack.table := rfl

/-- Hence the same charge and concentration estimates apply over the
selected finite field, using the original reference-field constants. -/
theorem PlacedStep.retable_measures (q : step.Index e) :
    ((step.retable t).result (e.specialize y hy) q).length = (step.result e q).length ∧
    ((step.retable t).result (e.specialize y hy) q).concentration = (step.result e q).concentration :=
  ⟨rfl,rfl⟩

end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedOldDirectory

/-! # Producing the old-cable part of the successor directory

The incoming site pointers and charge/orientation bits are read at stable cable IDs.
Spans and inverse-seed numbers are computed in batches from the physical inputs. Together
they form the actual source of the old-band, hook and residual serializers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows
open VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

/-- Relabel only the actual cables before allocating their intervals in public row order. -/
noncomputable def densePack {D M : ℕ} {P R : Type*} {bits : P → ℕ} (p : Pack D P bits R)
    (slot : p.layout.Edge ↪ Fin M) : Pack D P bits R :=
  ⟨Names.denseLayout p.layout slot, Names.tables p.layout (Names.denseRank p.layout slot).toEmbedding
    (fun i => p.layout.src ((Names.denseRank p.layout slot).symm i)) p.2⟩

/-- Bit pins copied from the old site/edge table. Padding sites only enter virtual rows. -/
structure Columns (σ : Type*) (M D w : ℕ) where
  /-- True precisely when a sparse old ID carries a cable. -/
  occupied : Fin M → σ
  /-- Orientation of the old cable in the selected bin. -/
  positive : Fin M → σ
  /-- Stable names of its source and target sites. -/
  endpoint : Fin M → Bool → Fin w → σ
  /-- Stable destination site of a virtual slot. -/
  padding : Serializer.Row M D → Fin w → σ

private abbrev Stage (σ : Type*) (M D w : ℕ) :=
  σ ⊕ (((Fin M × Band D) × CutCircuit.Result × Fin w) ⊕ (Fin M × Fin D × Fin w))

private def select {σ : Type*} {M D k w : ℕ} [NeZero D] (p : PublicPopulation.Pins (Fin M) σ k w)
    (col : Columns σ M D w) (z : Serializer.Row M D × Serializer.DirectoryInput w) : Stage σ M D w :=
  let r := z.1
  match z.2 with
  | .inl .occupied => .inl (col.occupied r.1)
  | .inl .charged => .inl (p.active r.1)
  | .inl .positive => .inl (col.positive r.1)
  | .inr (.oldSrc,j) => .inl (col.endpoint r.1 true j)
  | .inr (.oldDst,j) => .inl (col.endpoint r.1 false j)
  | .inr (.pad,j) => .inl (col.padding r j)
  | .inr (.span,j) => .inr (.inl ((r.1,r.2.1),.span,j))
  | .inr (.seed,j) => .inr (.inr (r.1,r.2.1.elim 0 Prod.fst,j))

private theorem span_eq {D m M : ℕ} [NeZero D] {K : Type*} {P : Type*} {bits : P → ℕ}
    (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin M) {A : Type} (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (names : A → ℕ) (c : p.layout.Edge) (b : Band D) :
    (CutCircuit.liveDescriptor p.layout slot bin perm m names c b).span =
      (layout (densePack p slot).layout (CutCircuit.denseBin p.layout slot bin) perm m).width
        (Names.denseSlot p.layout slot c,b) := by
  cases hb : bin c with
  | none =>
    rw [CutCircuit.live_frozen p.layout slot bin perm m names c hb b]
    apply Eq.symm
    apply frozen_width
    simpa only [CutCircuit.denseBin,Function.comp_apply,Equiv.symm_apply_apply] using hb
  | some a =>
    rw [CutCircuit.live_charged p.layout slot bin perm m names c a hb b]
    exact (descriptor_width _ _ _ _ _ _ _).symm

/-- Assemble every row required by the old-band serializer on the same physical dense pack.
The frame is selected before the old layout, its table entries, bins and orientations. -/
theorem old_directory_frames {D m : ℕ} [NeZero D] {K : Type*} [Field K]
    (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ C E : ℕ, ∀ (nSites M nSeeds k w : ℕ) {A : Type} {σ : Type*} [Fintype A] [Fintype σ]
      (p : PublicPopulation.Pins (Fin M) σ k w) (col : Columns σ M D w) (code : A ↪ Fin (2^k))
      (seed : A ≃ Fin nSeeds) (perm : Fin D → Equiv.Perm A), nSeeds ≤ 2^w →
      ∃ f : Frame σ (Serializer.Row M D × Serializer.DirectoryInput w),
        f.size ≤ (PublicPopulation.offsets p).size +
          PoolCircuit.scatterCost (Fintype.card A) M D C E k w +
          M*Fintype.card (Band D)*(48*w) + 1 + M*Fintype.card (Band D)*(3300*(w+1)^2) +
          (1 + D * (2*(Fintype.card A+M+1)*PublicPopulation.laneCost
            (Nat.clog 2 (Fintype.card A+M)) k w)) ∧
        ∀ {P : Type*} {bits : P → ℕ} (pack : Pack D P bits K) (bin : pack.layout.Edge → Option A)
          (positive : pack.layout.Edge → Bool) (oldSite : pack.layout.Site ↪ Fin nSites)
          (slot : pack.layout.Edge ↪ Fin M) (x : σ → Bool)
          (dummy : Fin (edgeCapacity e M nSeeds) → SiteShape e (densePack pack slot) A),
          PublicPopulation.Represents p pack.layout bin slot code x →
          (∀ a, count pack.layout bin a < 2^w) →
          (∀ c, value (x ∘ p.width (slot c)) = pack.layout.width c) →
          (∀ u, x (col.occupied u) = true ↔ u ∈ Set.range slot) →
          (∀ c, x (col.positive (slot c)) = positive c) →
          (∀ c, value (x ∘ col.endpoint (slot c) true) = (oldSite (pack.layout.src c)).val ∧
            value (x ∘ col.endpoint (slot c) false) = (oldSite (pack.layout.dst c)).val) →
          (∀ r, value (x ∘ col.padding r) = (siteRows e (densePack pack slot) oldSite seed.toEmbedding
            (dummy (Names.rowSlot (bandCandidate e nSeeds r.2.2 r.1 r.2.1)))).val) →
          ∀ r, Serializer.DirectoryRepresents e (densePack pack slot)
            (CutCircuit.denseBin pack.layout slot bin) perm (positive ∘ (Names.denseSlot pack.layout slot).symm)
            oldSite (CutCircuit.denseRows pack.layout slot) seed.toEmbedding dummy r
            (fun t => f.eval x (r,.inl t)) (fun t => value (fun j => f.eval x (r,.inr (t,j)))) := by
  obtain ⟨C,E,sc⟩ := CutCircuit.live_cut_frames D m hm
  refine ⟨C,E,fun nSites M nSeeds k w A σ _ _ p col code seed perm hn => ?_⟩
  obtain ⟨cuts,hc,ec⟩ := sc M k w p code perm
  obtain ⟨inv,hi,ei⟩ := PoolCircuit.inverse_seed_frames D k w p code
    (fun a => (seed a).castLE hn) perm
  let raw := parallelFrame (Frame.initial (id : σ → σ)) (parallelFrame cuts inv)
  let out := raw.select (select p col)
  refine ⟨out,?_,?_⟩
  · simp only [out,Frame.select_size,raw,parallelFrame_size,Frame.initial_size,zero_add]
    exact Nat.add_le_add hc (by simpa only [Fintype.card_fin] using hi)
  · intro P bits pack bin positive oldSite slot x dummy hx fit widths occupied orient endpoints pad r
    let L := (densePack pack slot).layout
    let f := CutCircuit.denseBin pack.layout slot bin
    let old := CutCircuit.denseRows pack.layout slot
    let q := Names.denseSlot pack.layout slot
    have hrow (c : pack.layout.Edge) : old (q c) = slot c := by simp [old,q,CutCircuit.denseRows]
    have hbin (c : pack.layout.Edge) : f (q c) = bin c := by simp [f,q,CutCircuit.denseBin]
    constructor
    · simp only [out,Frame.select_eval,select,raw,parallelFrame_eval_inl,Frame.initial_eval,id_eq,occupied]
      constructor
      · rintro ⟨c,h⟩
        exact ⟨q c,(hrow c).trans h⟩
      · rintro ⟨z,h⟩
        obtain ⟨c,rfl⟩ := q.surjective z
        exact ⟨c,(hrow c).symm.trans h⟩
    · intro z hz
      obtain ⟨c,rfl⟩ := q.surjective z
      have h := (hrow c).symm.trans hz
      simp only [out,Frame.select_eval,select,raw,parallelFrame_eval_inl,Frame.initial_eval,id_eq,← h]
      exact ⟨(hx.active c).trans (congrArg Option.isSome (hbin c).symm),
        (orient c).trans (congrArg positive (q.symm_apply_apply c).symm)⟩
    · intro z hz
      obtain ⟨c,rfl⟩ := q.surjective z
      have h := (hrow c).symm.trans hz
      simp only [out,Frame.select_eval,select,raw,parallelFrame_eval_inl,parallelFrame_eval_inr,
        Frame.initial_eval,id_eq,← h]
      have hsrc : L.src (q c) = pack.layout.src c := Names.src_slot _ _ _ c
      have hdst : L.dst (q c) = pack.layout.dst c := Names.dst_slot _ _ _ c
      refine ⟨(endpoints c).1.trans (congrArg (fun z => (oldSite z).val) hsrc.symm),
        (endpoints c).2.trans (congrArg (fun z => (oldSite z).val) hdst.symm),?_⟩
      exact (ec pack.layout bin slot x hx fit widths c r.2.1 .span).trans
        ((span_eq pack slot bin perm _ c r.2.1).trans (Serializer.emittedSpan_eq _ _ _ _ _ _).symm)
    · simpa only [out,Frame.select_eval,select,raw,parallelFrame_eval_inl,Frame.initial_eval,id_eq,Function.comp_def] using pad r
    · intro z hz d hband a ha
      obtain ⟨c,rfl⟩ := q.surjective z
      have h := (hrow c).symm.trans hz
      have key := hx.address c a ((hbin c).symm.trans ha)
      simpa only [out,Frame.select_eval,select,raw,parallelFrame_eval_inr,← h,hband,
        Option.elim_some,Fin.val_castLE,Equiv.toEmbedding_apply] using ei x (slot c) a key d

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckPackSelection

/-! # One circuit selects the finite pack motion and its deck translation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate
open VPVNP.VerifierNetwork (Frame)

/-- The selected motion, its two count banks, and the pullback tile address. -/
abbrev SelectionPins (B : Type*) (q l m w : ℕ) :=
  (ChoicePins B q l m w ⊕ CountBits B q l w) ⊕ Fin (keyWidth q l)

/-- Natural range and mean-bank invariants of the physical input at one pack. -/
structure PackInputFits {B : Type*} (q l m w P K A : ℕ)
    (x : Input B (Fin q → Deck l) m w → Bool) (base : B → ℚ) : Prop where
  /-- The previous accumulator is the cleared numerator of the previous means. -/
  mean : ∀ b, ((P * Fintype.card (Fin q → Deck l) : ℕ) : ℚ)*base b = meanNumerator x b
  /-- Bound on the stored previous numerator. -/
  old : ∀ b, meanNumerator x b ≤ A
  /-- Bounds on physical counts, including the prior bank. -/
  counts : ∀ s b g, inputCounts x s b g ≤ K
  /-- A common bit width for counts and all scalar charge comparisons. -/
  width : let n := Fintype.card (Fin q → Deck l)
    choiceBits n (P*n) K (A+P*(n*K)) ≤ w

/-- Uniform source mean at one tile, independent of the tile by deck averaging. -/
noncomputable def packMean {B : Type*} {q l m w : ℕ} (prob : Fin m → ℚ)
    (x : Input B (Fin q → Deck l) m w → Bool) (b : B) : ℚ :=
  PackedDeckMean.mean prob (fun c => inputCounts x (some c)) b 1

/-- Meaning of every output port, and the conditional-expectation guarantee
of the combined finite-motion and deck choice. -/
structure PackSelected {B : Type*} [Fintype B] {q l m w : ℕ} (P : ℕ) (prob : Fin m → ℚ)
    (x : Input B (Fin q → Deck l) m w → Bool) (base : B → ℚ)
    (y : SelectionPins B q l m w → Bool) (j : Fin m) (h : Fin q → Deck l) : Prop where
  /-- The first minimizing finite motion is the unique flagged ordinal. -/
  flags : ∀ i, y (.inl (.inl (.inr i))) = true ↔ i = j
  /-- Every unselected count bank remains available to subsequent geometric reads. -/
  original : ∀ p, y (.inl (.inl (.inl (.inl p)))) = x (.inl p)
  /-- Both banks of the selected comparison, in the order expected by deck arithmetic. -/
  banks : ∀ p, y (.inl (.inr p)) = bankWord x j p
  /-- The pullback translation for counts; the physical posttranslation is its inverse. -/
  key : ∀ b, y (.inr b) = keyWord q l h b
  /-- The new accumulated bin means, with the same fixed probability denominator. -/
  updated : ∀ b, ((P * Fintype.card (Fin q → Deck l) : ℕ) : ℚ) * (base b + packMean prob x b) =
    meanNumerator (fun a => y (.inl (.inl (.inl a)))) b
  /-- The actual full choice costs no more than the average over both random choices. -/
  increment_le : CoverDeck.increment (centeredPrior (bankWord x j) base)
    (candidateCounts (bankWord x j)) (packMean prob x) h ≤
    ∑ i, prob i * uniformScore (inputCounts x none) (inputCounts x (some i)) base (packMean prob x)

private theorem first_minimum {m : ℕ} (prob score : Fin m → ℚ) (hn : ∀ i, 0 ≤ prob i)
    (hs : ∑ i, prob i = 1) :
    ∃ j, (List.finRange m).argmin score = some j ∧ score j ≤ ∑ i, prob i * score i := by
  have hm : 0 < m := by
    by_contra! hz
    have he : m = 0 := by omega
    subst m
    simp at hs
  cases he : (List.finRange m).argmin score with
  | none =>
    have hlen := congrArg List.length (List.argmin_eq_none.mp he)
    simp at hlen
    omega
  | some j =>
    refine ⟨j,rfl,?_⟩
    calc
      score j = ∑ i, prob i * score j := by rw [← Finset.sum_mul,hs,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (List.le_of_mem_argmin (List.mem_finRange i) he) (hn i)

/-- One shared circuit for the exact two-part choice. The finite probability
denominator is selected before the cover level. -/
theorem packSelection_frames (B : Type) [Fintype B] (q m : ℕ) (prob : Fin m → ℚ)
    (hn : ∀ i, 0 ≤ prob i) (hsum : ∑ i, prob i = 1) :
    ∃ P U t C e M z D p : ℕ, 0 < P ∧ ∀ (l w : ℕ), 1 ≤ l → P < 2^w →
      ∃ f : Frame (Input B (Fin q → Deck l) m w) (SelectionPins B q l m w),
        f.size ≤ PackedDeckMean.candidateCost B (Fin q → Deck l) m w U t C e M z +
          Fintype.card (CountBits B q l w)*(4*m+1) + Fintype.card (Fin q → Deck l)*D*(l+w+1)^p ∧
        ∀ x base K A, PackInputFits q l m w P K A x base →
          ∃ j h, PackSelected P prob x base (f.eval x) j h := by
  obtain ⟨U,t,C,e,M,z,hfinite⟩ := PackedDeckMean.weightedChoice_frames
  obtain ⟨P,hP,makeFinite⟩ := hfinite m prob hn hsum
  obtain ⟨D,p,makeDeck⟩ := translationChoice_frames B q
  refine ⟨P,U,t,C,e,M,z,D,p,hP,?_⟩
  intro l w hl hw
  obtain ⟨win,hsize,horig,hwin⟩ := makeFinite B (Fin q → Deck l) w hw
  obtain ⟨deck,hdeck,choose⟩ := makeDeck l w hl
  let staged := (packBanks B q l m w).withInput.subst win
  let next := (deck.subst (Frame.initial (Sum.inr : CountBits B q l w → ChoicePins B q l m w ⊕ _))).withInput
  let f := next.subst staged
  refine ⟨f,?_,?_⟩
  · simpa [f,next,staged] using Nat.add_le_add (Nat.add_le_add hsize (packBanks_size B q l m w)) hdeck
  · intro x base K A hx
    obtain ⟨hmean,hflag⟩ := hwin x base K A hx.mean hx.old hx.counts hx.width
    let score i := uniformScore (inputCounts x none) (inputCounts x (some i)) base (packMean prob x)
    obtain ⟨j,hj,havg⟩ := first_minimum prob score hn hsum
    have flags (i : Fin m) : win.eval x (.inr i) = true ↔ i=j := by
      rw [hflag]
      change (List.finRange m).argmin score = some i ↔ _
      rw [hj,Option.some.injEq]
      exact eq_comm
    have hb := packBanks_eval (win.eval x) x j (horig x) flags
    have hmid : staged.eval x = Sum.elim (win.eval x) (bankWord x j) := by
      funext a
      cases a <;> simp [staged,hb]
    let n := Fintype.card (Fin q → Deck l)
    let L := A+P*(n*K)
    have hL : L < 2^w := (fields_fit n (P*n) K L).2.trans_le (Nat.pow_le_pow_right (by decide) hx.width)
    have hcap : n*K < 2^w := lt_of_le_of_lt (by
      have hmult := Nat.mul_le_mul_right (n*K) (show 1 ≤ P from hP)
      dsimp [L]
      simpa only [one_mul] using hmult.trans (Nat.le_add_left _ A)) hL
    have hfits (s : Bool) (b : B) : (∑ g, physicalCount (bankWord x j) s b g) < 2^w := by
      have h := Finset.sum_le_sum (s := Finset.univ) (fun g _ => hx.counts (if s then some j else none) b g)
      exact (by simpa [n] using h : (∑ g, physicalCount (bankWord x j) s b g) ≤ n*K).trans_lt hcap
    obtain ⟨h,hkey,hbound⟩ := choose (bankWord x j) base (packMean prob x) hfits
    have hroute : (Frame.initial (Sum.inr : CountBits B q l w → ChoicePins B q l m w ⊕ _)).eval
        (staged.eval x) = bankWord x j := by funext a; simp [hmid]
    have first (a : ChoicePins B q l m w) : f.eval x (.inl (.inl a)) = win.eval x a := by
      simp [f,next,hmid]
    refine ⟨j,h,⟨fun i => by rw [first]; exact flags i,
      fun p => by rw [first]; exact horig x p, fun a => by simp [f,next,hmid],
      fun b => by simp [f,next,hroute,hkey],?_,?_⟩⟩
    · intro b
      have hbank : (fun a => f.eval x (.inl (.inl (.inl a)))) = win.eval x ∘ Sum.inl :=
        funext fun a => first (.inl a)
      rw [hbank]
      exact hmean b
    · apply hbound.trans
      change score j ≤ ∑ i, prob i * score i
      exact havg

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end
