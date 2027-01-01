module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0156
public import OAI.Computability.BorderVNP.PlaneProof.S0143
public import OAI.Computability.BorderVNP.PlaneProof.S0161
public import OAI.Computability.BorderVNP.PlaneProof.S0047
public import OAI.Computability.BorderVNP.PlaneProof.S0102
public import OAI.Computability.BorderVNP.PlaneProof.S0095
public import OAI.Computability.BorderVNP.PlaneProof.S0162
public import OAI.Computability.BorderVNP.PlaneProof.S0006
public import OAI.Computability.BorderVNP.PlaneProof.S0153
public import OAI.Computability.BorderVNP.PlaneProof.S0082
public import OAI.Computability.BorderVNP.PlaneProof.S0163
public import OAI.Computability.BorderVNP.PlaneProof.S0116
public import OAI.Computability.BorderVNP.PlaneProof.S0128
public import OAI.Computability.BorderVNP.PlaneProof.S0137

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAMEntry

/-! # The actual finite-opcode processor for the §10.2 residue matrix entry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM RoutingISA ResiduePins ResidueBox ResidueIndex ResidueFourier
open ResidueEntryInput ResidueEntryBudget
open scoped BigOperators Classical

variable {σ ι J E K : Type*} [Fintype σ] [Fintype ι] [Fintype J] [Field E] [Field K] [Fintype K]
variable {p idx D d w m : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

set_option maxHeartbeats 2000000 in
/-- Once per chart, choose the Boolean advice for the finite opcode table.
For every queried pair of pins and every vector of parameter and gadget
multiplicities, the prime-field reduction of the actual number of native
accepting traces equals the specified residue matrix entry. -/
theorem exists_native_entry (BE : Module.Basis (Fin D) (ZMod p) E)
    (BK : Module.Basis (Fin d) (ZMod p) K) (φ : E →ₐ[ZMod p] K)
    (hp : p < 2 ^ w) (q H width s : ℕ) (hq : 0 < q)
    (hidx : 2*H*q+3*H+q+width+1 < 2^idx) (g : ι → MvPolynomial (Option σ) E)
    (hdeg : width = (q-1) * ∑ t, (g t).totalDegree) (hfield : width < Fintype.card Kˣ)
    (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    let h := Fintype.card (Option σ)
    let b := Nat.clog 2 p
    let dag := gadgetBudget (Fintype.card ι) h s (q-1).size (Fintype.card Kˣ-1).size idx (Fintype.card J) m
    ∃ k ≤ jointBudget h idx D d w (Fintype.card J) m dag,
      ∃ C : BooleanTranscript.Circuit (Fin (Fintype.card (Input σ idx D J m d w b))) k,
        ∀ (wordWidth : ℕ) (pub : Arg → Word wordWidth) (mac : TeamOpcode.Macros wordWidth 8)
          (base advice : ℕ) (state : Bank wordWidth) (mem : Memory wordWidth),
        gateBase base (Fintype.card (Query σ idx D J m)) (Fintype.card (Guess σ d w b)) + k ≤ advice →
        advice + 3*k < 2^wordWidth →
        ∀ (i j : Index (Fin D) σ H) (μ : Exponent σ), Fits H μ →
        ∀ δ : J → ℕ, (∀ l, δ l < 2^m) →
          let query := encodeQuery idx H m i.2.val μ j.2.val i.1 j.1 δ
          (Nat.card (typedPaths (G := Guess σ d w b) pub mac base advice C query state mem) : ZMod p) =
            weights BE H q hq g (.id E) μ (∏ l, gadgets l ^ δ l) i j := by
  intro h b dag
  obtain ⟨k,hk,C,count⟩ := ResidueEntryVerifier.exists_reader (idx := idx) (m := m) BE BK φ hp q H width s
    hq hidx g hdeg hfield hg gadgets
  refine ⟨k,hk,C,?_⟩
  intro W pub mac base advice state mem hspace hlimit i j μ hm δ hδ query
  have hh := typed_count (Q := Query σ idx D J m) (G := Guess σ d w b)
    pub mac base advice C query state mem ⟨hspace,hlimit⟩
  have cast := congrArg (fun z : ℤ => (z : ZMod p)) hh
  push_cast at cast
  refine cast.trans (Eq.trans ?_ (count i j μ hm δ hδ))
  apply Finset.sum_congr (Finset.ext (fun _ => by simp)) (fun _ _ => rfl)

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzHopCatalog

/-!
# Oriented segment templates and the transition back to site packs

The subdivision geodesics have strictly positive, level-independent lengths.
Their finitely many endpoint pairs admit the normalized midpoint presentation
used by the frame motions. When an epoch rounds its short segments back to
sites, the resulting pack carries an allowed route for every nonlocal charged
wire, ready for the next epoch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane BorderVNP.Epoch BorderVNP.Shortening
open scoped Classical

variable {I : Type*} [Fintype I] {L h : ℝ}

/-- The geometric midpoint and oriented unit tangent template of one catalog segment. -/
structure FramedHop (t : Hop I L h) where
  /-- Center in the lifted host. -/
  center : HyperbolicHost I
  /-- Unit product direction, including possible zero component speeds. -/
  direction : PiLp 2 (fun _ : I => ℂ)
  /-- Unit speed on the full product. -/
  unit : ‖direction‖ = 1
  /-- The catalog's first endpoint. -/
  first : shiftTo center (productLine direction (-(hopLength h t.1/2))) = hopPosition t 0
  /-- The catalog's second endpoint. -/
  last : shiftTo center (productLine direction (hopLength h t.1/2)) = hopPosition t 1

/-- Fix an oriented midpoint line for each of the finitely many strictly positive catalog hops. -/
noncomputable def framedHop (hh : 0 < h) (t : Hop I L h) : FramedHop t := by
  apply Classical.choice
  have hp : 0 < dist (hopPosition t 0) (hopPosition t 1) :=
    (dist_hopPosition hh t).symm ▸ (hopLength_bounds hh t.1).1
  obtain ⟨c,v,hv,ha,hb⟩ := exists_product_midpoint_line _ _ (dist_pos.mp hp)
  rw [dist_hopPosition hh t] at ha hb
  exact ⟨⟨c,v,hv,ha,hb⟩⟩

/-- The oriented template gives a fixed integral carry for the tile of its center. -/
noncomputable def centerCarry (hh : 0 < h) (t : Hop I L h) : I → gamma 1 :=
  fun i => (Frame.toBaseTile ((framedHop hh t).center i))⁻¹

/-- The tile in which an oriented midpoint is binned is a table offset of its start tile. -/
theorem centerAddress (hh : 0 < h) (t : Hop I L h) (d : ℕ) (a : I → gamma 1) :
    productAddress d (productProjection (d+1) (translatePoint a (framedHop hh t).center)) =
      reduceMove d a * reduceMove d (centerCarry hh t) := productAddress_translate _ _ _

/-- Along the true fixed geodesic, all points of a catalog hop stay within the overall
site displacement budget. -/
theorem hop_in_ball (hh : 0 < h) (t : Hop I L h) {f : ℝ} (hf : f ∈ Icc 0 1) :
    hopPosition t f ∈ Metric.closedBall (productOrigin I) L := by
  have hn : (hopCount L h : ℝ) ≠ 0 := by simp [hopCount]; positivity
  have hle : (t.2.val : ℝ)+1 ≤ hopCount L h := by exact_mod_cast t.2.isLt
  have hp := (hopLength_bounds hh t.1).1
  rw [Metric.mem_closedBall,hopPosition,← (moveLine t.1).start,(moveLine t.1).isometry.dist_eq,Real.dist_eq,sub_zero]
  rw [abs_of_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hf.1) hp.le)]
  calc
    _ ≤ (hopCount L h : ℝ)*hopLength h t.1 := mul_le_mul_of_nonneg_right (by linarith [hf.2]) hp.le
    _ = moveLength t.1.val := by dsimp [hopLength]; field_simp
    _ ≤ L := (mem_allowedMoves.mp t.1.2).2

/-- Beyond a fixed level the actual projected, translated wire has precisely its catalogued
length at each subdivision hop. -/
theorem eventually_hop_length (hh : 0 < h) : ∃ l, ∀ d ≥ l, ∀ (a : I → gamma 1) (t : Hop I L h),
    dist (productProjection d (translatePoint a (hopPosition t 0)))
      (productProjection d (translatePoint a (hopPosition t 1))) = hopLength h t.1 := by
  obtain ⟨l,hl⟩ := eventually_productProjection_isometry (I := I) L
  refine ⟨l,?_⟩
  intro d hd a t
  let o := translatePoint a (productOrigin I)
  have hin (f : ℝ) (hf : f ∈ Icc 0 1) : translatePoint a (hopPosition t f) ∈ Metric.closedBall o L :=
    ((translatePoint_isometry a).dist_eq _ _).le.trans (hop_in_ball hh t hf)
  exact ((hl d hd o).dist_eq ⟨_,hin 0 (by simp)⟩ ⟨_,hin 1 (by simp)⟩).trans
    (((translatePoint_isometry a).dist_eq _ _).trans (dist_hopPosition hh t))

/-- All short endpoint pairs round to a pack with genuine allowed site moves, uniformly over
the tensor tables, the nonlocal subset, and the depth of the cover. -/
theorem rounded_site_routes (h : ℝ) : ∃ L : ℝ, 0 < L ∧
    (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) → s ∈ allowedMoves I L) ∧
    ∀ {D d : ℕ} {P R : Type*} {bits : P → ℕ} (p : Pack D P bits R)
      (atPoint : p.layout.Site → SurfaceHost I (d+1)) (charged : p.layout.Edge → Bool),
    (∀ e, charged e → dist (atPoint (p.layout.src e)) (atPoint (p.layout.dst e)) ≤ h) →
    ∃ routes : SiteRoutes p I d L, (∀ v, reduceMove d (routes.origin v) = productAddress d (atPoint v)) ∧
      (∀ e, routes.active e ↔ charged e ∧
        productAddress d (atPoint (p.layout.src e)) ≠ productAddress d (atPoint (p.layout.dst e))) ∧
      ∀ v i, routes.site v i = roundedSite d (atPoint v i) := by
  obtain ⟨L,hL,hgen,hpair⟩ := exists_move_budget (I := I) h
  refine ⟨L,hL,hgen,?_⟩
  intro D d P R bits p pos charged hc
  let a (v : p.layout.Site) (i : I) : gamma 1 := (productAddress d (pos v) i).out
  have ha (v : p.layout.Site) : reduceMove d (a v) = productAddress d (pos v) :=
    funext (fun i => Quotient.out_eq _)
  let active (e : p.layout.Edge) := decide (charged e ∧
    productAddress d (pos (p.layout.src e)) ≠ productAddress d (pos (p.layout.dst e)))
  have hs (e : p.layout.Edge) (he : active e) : ∃ s ∈ allowedMoves I L,
      productAddress d (pos (p.layout.dst e)) = productAddress d (pos (p.layout.src e)) * reduceMove d s := by
    have he' := of_decide_eq_true he
    exact hpair d _ _ (hc e he'.1) he'.2
  let routes : SiteRoutes p I d L :=
    { origin := a, active := active, step := fun e he => ⟨(hs e he).choose,(hs e he).choose_spec.1⟩
      aligned := fun e he => by rw [ha,ha]; exact (hs e he).choose_spec.2 }
  refine ⟨routes,ha,fun e => by simp [routes,active],?_⟩
  intro v i
  exact congrArg (deckSite d) (congrFun (ha v) i)

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPlacedStep

/-!
# Placed packs and one physical node of an epoch

A node combines the concrete valued networks of its children. Its selector
histogram indexes the output and its measured coordinates are evaluated
from the same quotient placements and edge widths used to prove the two
shortening estimates. Input midpoints may be specified by the geodesic
subdivision, and new midpoints are chosen on the sewn quotient segments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Cover Crossing Epoch Packing CombiningStep Finset
open scoped Classical

/-- A pack at a specified cover level with its actual quotient sites, public
charge mask, and midpoints for the tile population. -/
structure PlacedPack (D : ℕ) (P : Type) (bits : P → ℕ) (K : Type*) (I : Type) [Fintype I] (d : ℕ) where
  /-- The physical layout and its local coefficient tables. -/
  pack : Pack D P bits K
  /-- Quotient sites occupied by its vertices. -/
  site : pack.layout.Site → SurfaceHost I (d+1)
  /-- All designated charged edges, including coincident ones. -/
  charged : pack.layout.Edge → Bool
  /-- The chosen midpoint of each cable. -/
  midpoint : pack.layout.Edge → SurfaceHost I (d+1)

variable {D m d d' k : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} {I : Type} [Fintype I]

namespace PlacedPack

variable (p : PlacedPack D P bits K I d)

/-- Unnormalized total charged length W. -/
noncomputable def length : ℝ := chargedLength p.pack.layout p.site p.charged

/-- Only positive-length charged edges contribute to the population of
the tile of their chosen midpoint. -/
def occupies (t : I → Deck (d+1)) (c : p.pack.layout.Edge) : Prop :=
  p.charged c = true ∧ p.site (p.pack.layout.src c) ≠ p.site (p.pack.layout.dst c) ∧
    productTileName d (p.midpoint c) = t

/-- The unnormalized intermediate concentration X of this pack. -/
noncomputable def concentration : ℝ := tileNorm fun t => testedWidth p.pack.layout.width (p.occupies t)

/-- Both measured quantities are nonnegative on every actual branch. -/
theorem nonneg : 0 ≤ p.length ∧ 0 ≤ p.concentration := by
  refine ⟨sum_nonneg fun c _ => ?_,mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩
  split_ifs <;> positivity

end PlacedPack

variable [NeZero D] [Field K] {B : Type} [Fintype B]

/-- An actual combining operation on the disjoint union of the child packs.
Its data may depend on all the previously selected public histories. -/
structure PlacedStep (m : ℕ) (B : Type) [Fintype B] (d' : ℕ) (child : Fin k → PlacedPack D P bits K I d) where
  /-- Measured bin tag of each cable after moving the disjoint children. -/
  bin : (parallelPacks (fun i => (child i).pack)).layout.Edge → Option ((I → Deck (d'+1)) × B)
  /-- Signed direction permutations used by the pool allocation. -/
  perm : Fin D → Equiv.Perm ((I → Deck (d'+1)) × B)
  /-- The carried orientation of each cable in this union. -/
  positive : (parallelPacks (fun i => (child i).pack)).layout.Edge → Bool
  /-- Input placements after the chosen motions and the new seed charts. -/
  placed : Placement (m := m) (parallelPacks fun i => (child i).pack) bin perm I (SurfaceHost I (d'+1))

namespace PlacedStep

variable {child : Fin k → PlacedPack D P bits K I d} (s : PlacedStep m B d' child)
variable (e : PaidIdentity K D m)

/-- This operation's attained joint histogram indices. -/
abbrev Index := Counts e (parallelPacks fun i => (child i).pack) s.bin s.perm

/-- The measured pack of a public output histogram. -/
noncomputable def result (q : s.Index e) : PlacedPack D (Fin k × P) (fun z => bits z.2) K I d' where
  pack := output e _ s.bin s.perm s.positive (0,false) q
  site := s.placed.postSites _ s.bin s.perm e s.positive q
  charged := postMask _ s.bin s.perm e s.positive q
  midpoint := s.placed.outputMidpoint _ s.bin s.perm e s.positive q

/-- The measured length agrees with the first physical row's coordinate. -/
theorem length_result (q : s.Index e) : (s.result e q).length =
    s.placed.result e _ s.bin s.perm s.positive q := rfl

set_option maxHeartbeats 1200000 in
/-- The midpoint concentration agrees with the second physical row's coordinate. -/
theorem concentration_result (q : s.Index e) : (s.result e q).concentration =
    s.placed.outputConcentration _ s.bin s.perm e s.positive q := rfl

set_option maxHeartbeats 1200000 in
/-- Summing these very same measured output packs preserves the arbitrary
tensor of the disjoint input children, with arbitrary outside connections. -/
theorem tensor_sum (x : Ports fun z : Fin k × P => bits z.2) :
    (parallelPacks (fun i => (child i).pack)).tensor x =
      ∑ q : s.Index e, (s.result e q).pack.tensor x :=
  by
    refine (exact_sum e _ s.bin s.perm s.positive (0,false) x).trans ?_
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext q
    simp

/-- Geometric conservation for each oriented child cable. Motion may discard
a charge tag on a coincident cable, whose contribution to length is zero. -/
def KeepsLength : Prop :=
  ∀ i (c : (child i).pack.layout.Edge),
    (if (s.bin ⟨i,c⟩).isSome then
      dist (s.placed.old ⟨i,(child i).pack.layout.src c⟩) (s.placed.old ⟨i,(child i).pack.layout.dst c⟩)
    else 0) = (if (child i).charged c then dist ((child i).site ((child i).pack.layout.src c))
      ((child i).site ((child i).pack.layout.dst c)) else 0)

omit [Field K] in
/-- Cablewise preservation identifies the moved union's total W with
the sum of the lengths of the actual children. -/
theorem input_length (keeps : s.KeepsLength) :
    s.placed.input _ s.bin s.perm = ∑ i, (child i).length := by
  unfold Placement.input PlacedPack.length chargedLength
  let cost (c : Σ i, (child i).pack.layout.Edge) : ℝ :=
    if (s.bin c).isSome then ((child c.1).pack.layout.width c.2 : ℝ) *
      dist (s.placed.old ⟨c.1,(child c.1).pack.layout.src c.2⟩)
        (s.placed.old ⟨c.1,(child c.1).pack.layout.dst c.2⟩) else 0
  refine (Fintype.sum_sigma cost).trans ?_
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro c _
  dsimp only [cost]
  simpa only [mul_ite, mul_zero] using congrArg (((child i).pack.layout.width c : ℝ) * ·) (keeps i c)

end PlacedStep
end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverSiteRoundingFinite

/-!
# Final rounding on any finite product of congruence surfaces

The frame motion table and tile loads are invariant under renaming the
coordinate set. This allows the same table to be used directly on a host
whose factors are indexed by the sign vectors of the crossing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Finset BorderVNP.Cover.Frame
open scoped Classical

/-- The bit recorded if the two endpoints round to distinct product sites. -/
noncomputable def coordinateRoundingFailure {I : Type*} (d : ℕ) (x y : I → Surface (d+1)) : ℝ :=
  if (fun i => roundedSite d (x i)) = (fun i => roundedSite d (y i)) then 0 else 1

private theorem rounding_reindex {I : Type*} {q : ℕ} (e : I ≃ Fin q) (d : ℕ) (x y : I → Surface (d+1)) :
    productRoundingFailure d (x ∘ e.symm) (y ∘ e.symm) = coordinateRoundingFailure d x y := by
  have he : (fun i => roundedSite d (x (e.symm i))) = (fun i => roundedSite d (y (e.symm i))) ↔
      (fun i => roundedSite d (x i)) = (fun i => roundedSite d (y i)) := by
    constructor
    · intro h; exact funext fun i => by simpa using congrFun h (e i)
    · intro h; exact funext fun i => congrFun h (e.symm i)
  simp only [productRoundingFailure,coordinateRoundingFailure,Function.comp_apply,he]

private theorem tileConcentration_reindex {E T U : Type*} [Fintype E] [Fintype T] [Fintype U]
    [DecidableEq T] [DecidableEq U] (e : T ≃ U) (loc : E → T) (w : E → ℝ) :
    tileConcentration (tileMass (e ∘ loc) w) = tileConcentration (tileMass loc w) := by
  have h (t) : tileMass (e ∘ loc) w (e t) = tileMass loc w t := by simp [tileMass]
  unfold tileConcentration Epoch.binEnergy
  rw [Fintype.card_congr e,← e.sum_comp (fun u => (tileMass (e ∘ loc) w u)^2)]
  simp only [h]

/-- A single finite Hecke table controls total rounded width and both endpoint
loads on every finite product, with the same constants on every level. -/
theorem finite_site_rounding_bounds : ∃ C ≥ (0:ℝ), ∀ {L : Type} [Fintype L] (r : L → ℝ),
    (∀ l, 0 ≤ r l) → (∀ l, 4*r l ≤ 1) →
    ∃ (a m : ℕ) (u : Fin m → SL) (hu : ∀ i, Clears (u i) a),
    ∀ (I : Type*) [Fintype I] (ρ : ℝ), ∃ N : ℕ, ∀ d {W : Type*} [Fintype W] (ℓ : W → L) (w : W → ℝ),
      (∀ j, 0 ≤ w j) →
      ∀ (c : W → I → Surface (d+2+2*a)) (p : W × Bool → I → Surface (d+2+2*a)),
      (∀ j k, dist (p (j,false) k) (p (j,true) k) ≤ r (ℓ j)) →
      (∀ b k, dist (c b.1 k) (p b k) ≤ ρ) →
      ∃ σ : I → Fin m,
      let out (b : W × Bool) (k : I) := surfaceMotion (hu (σ k)) (d+2) (p b k)
      let keep (j : W) := w j * coordinateRoundingFailure (d+1) (out (j,false)) (out (j,true))
      let centers (j : W) (k : I) := addressAt (d+2+2*a) (by omega) (c j k)
      let ends (b : W × Bool) (k : I) := surfaceAddress (d+1) (roundedSite (d+1) (out b k))
      (∑ j, keep j) ≤ Fintype.card I*C * ∑ j, w j * r (ℓ j) ∧
        tileConcentration (tileMass ends (fun b => keep b.1)) ≤
          2*N * tileConcentration (tileMass centers w) := by
  obtain ⟨C,hC,choose⟩ := site_rounding_bounds
  refine ⟨C,hC,?_⟩
  intro L _ r hr hsmall
  obtain ⟨a,m,u,hu,h⟩ := choose r hr hsmall
  refine ⟨a,m,u,hu,?_⟩
  intro I _ ρ
  let e := Fintype.equivFin I
  obtain ⟨N,hN⟩ := h (Fintype.card I) ρ
  refine ⟨N,?_⟩
  intro d W _ ℓ w hw c p hd hc
  obtain ⟨σ,hσ⟩ := hN d ℓ w hw (fun j => c j ∘ e.symm) (fun b => p b ∘ e.symm)
    (fun j k => hd j (e.symm k)) (fun b k => hc b (e.symm k))
  refine ⟨σ ∘ e,?_⟩
  intro out keep centers ends
  let key (l : ℕ) := e.arrowCongr (Equiv.refl (Deck l))
  have moved (b : W × Bool) (k : Fin (Fintype.card I)) :
      surfaceMotion (hu (σ k)) (d+2) (p b (e.symm k)) = out b (e.symm k) := by
    simp [out]
  have hk (j : W) : w j * productRoundingFailure (d+1)
      (fun k => surfaceMotion (hu (σ k)) (d+2) (p (j,false) (e.symm k)))
      (fun k => surfaceMotion (hu (σ k)) (d+2) (p (j,true) (e.symm k))) = keep j := by
    simp_rw [moved]; exact congrArg (w j * ·) (rounding_reindex e (d+1) (out (j,false)) (out (j,true)))
  dsimp only [Function.comp_apply] at hσ
  simp_rw [hk] at hσ
  refine ⟨hσ.1,?_⟩
  have hl := hσ.2
  simp_rw [moved] at hl
  change tileConcentration (tileMass (key (d+2) ∘ ends) (fun b => keep b.1)) ≤
    2*N * tileConcentration (tileMass (key (d+2+2*a) ∘ centers) w) at hl
  simpa only [tileConcentration_reindex] using hl

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochRoundRecords

/-!
# Retained public and expanded records at the final site motion

Every old descriptor is tested at the moved location of its own incident site.
This treats both ends of a long uncharged cable separately. The motion has
boundedly many input tiles per output tile, and rounding preserves that tile
name.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open BorderVNP.Crossing BorderVNP.Shortening BorderVNP.Cover BorderVNP.Cover.Frame Finset
open scoped Classical

private theorem width_test_mono {E : Type*} [Fintype E] (f : E → ℕ) {s t : E → Prop}
    (h : ∀ x, s x → t x) : testedWidth f s ≤ testedWidth f t := by
  unfold testedWidth
  apply sum_le_sum
  intro x _
  by_cases hs : s x
  · simp [hs,h x hs]
  · simp [hs]

private theorem localRecords_mono {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (ex : Bool) (prior payload : N.Site → ℕ) {s t : N.Site → Prop}
    (h : ∀ v, s v → t v) : localRecords N ex prior payload s ≤ localRecords N ex prior payload t := by
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (width_test_mono _ h)
    (width_test_mono _ (fun e => h (N.src e)))) (width_test_mono _ (fun e => h (N.dst e))))
      (width_test_mono _ (fun p => h (N.attach p)))

/-- One uniform per-tile record factor works for every candidate final motion, for both
public and expanded data, and includes all original boxes, ports, ends and histories. -/
theorem final_round_record_bounds (a : ℕ) (I : Type) [Fintype I] : ∃ C : ℕ, ∀ d (g : I → SL) (hg : ∀ i, Clears (g i) a)
    {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (x : N.Site → SurfaceHost I (d+2+2*a)) (prior payload : N.Site → ℕ) (ex : Bool)
    (M : ℕ), (∀ s, localRecords N ex prior payload (fun v =>
        (fun k => addressAt (d+2+2*a) (by omega) (x v k)) = s) ≤ M) →
    ∀ t, localRecords N ex prior payload (fun v =>
        (fun k => surfaceAddress (d+1) (roundedSite (d+1) (surfaceMotion (hg k) (d+2) (x v k)))) = t) ≤ C*M := by
  classical
  obtain ⟨C,hC⟩ := finite_product_motion_neighbors 0 a I
  refine ⟨C,?_⟩
  intro d g hg D P _ bits N x prior payload ex M hm t
  obtain ⟨sources,hin,_,hmem⟩ := hC d g hg
  let src (v : N.Site) (k : I) := addressAt (d+2+2*a) (by omega) (x v k)
  let dest (v : N.Site) (k : I) := surfaceAddress (d+1) (surfaceMotion (hg k) (d+2) (x v k))
  have he (v : N.Site) : src v ∈ sources (dest v) := hmem (fun k => x v k) (fun k => x v k) (by simp)
  simp only [surfaceAddress_roundedSite]
  change localRecords N ex prior payload (fun v => dest v = t) ≤ C*M
  calc
    _ ≤ localRecords N ex prior payload (fun v => src v ∈ sources t) :=
      localRecords_mono (s := fun v => dest v = t) (t := fun v => src v ∈ sources t)
        _ _ _ _ (fun v hv => hv ▸ he v)
    _ = _ := localRecords_near _ _ _ _ src (sources t)
    _ ≤ ∑ _s ∈ sources t, M := sum_le_sum (fun s _ => hm s)
    _ ≤ C*M := by simpa using Nat.mul_le_mul_right M (hin t)

end Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenCatalogBounds

/-!
# Uniform charged-wire types in the next round

Finite chart templates bound every inserted interior wire. A hook uses its
own old endpoint lift, so its length is bounded by the bin tolerance plus a
template distance. Retained charged wires keep their old length bound.
Consequently the finite catalog of relative segments contains every positive
charged output and has a positive minimum length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Catalog Set
open scoped Classical

namespace AddressPartition

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits} {A : Type} [Fintype A]
variable {Q : Type*} [PseudoMetricSpace Q]

/-- Every charged wire in the sewn pack is a retained wire, a named hook,
or one of the profile's internal cables. Bounds on these three classes suffice. -/
theorem edge_bound (t : AddressPartition N A)
    (G : ∀ a, Network D (N.CutPorts (t.part a)) (N.cutWidths (t.part a)))
    (old : N.Site → Q) (sites : ∀ a, (G a).Site → Q) (charged : N.Edge → Bool) {L : ℝ}
    (hret : ∀ c, charged c = true → dist (old (N.src c)) (old (N.dst c)) ≤ L)
    (hhook : ∀ a k, dist (oldEndpoint N (t.part a) old k) (sites a ((G a).attach k)) ≤ L)
    (hint : ∀ a c, dist (sites a ((G a).src c)) (sites a ((G a).dst c)) ≤ L) :
    let out := (N.cut t.selected).sew (t.parallel G)
    let z : out.Site → Q := Sum.elim old (t.parallelSites G sites)
    ∀ c : out.Edge, profileCharges N t.selected (t.parallel G) charged c = true →
      dist (z (out.src c)) (z (out.dst c)) ≤ L := by
  intro out z c hc
  rcases c with k | c | ⟨a,c⟩
  · obtain ⟨⟨a,u⟩,rfl⟩ := t.portIndex.surjective k
    change dist (oldEndpoint N t.selected old (t.includePort a u))
      (t.parallelSites G sites ((t.parallel G).attach (t.includePort a u))) ≤ L
    rw [t.attach_include]
    cases u with
    | inl e => exact hhook a (.inl e)
    | inr e => exact hhook a (.inr e)
  · exact hret c.val hc
  · exact hint a c

end AddressPartition

namespace Catalog

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {I : Type*} [Fintype I]

/-- The finite catalog's radii are the actual half-lengths of its wires. -/
theorem SegmentType.distance_ends (v : SegmentType I) : dist v.ends.1 v.ends.2 = 2*v.radius := by
  unfold SegmentType.ends
  rw [(shiftTo_isometry v.center).dist_eq, dist_productLine, v.unit, mul_one]
  rw [show -v.radius-v.radius = -(2*v.radius) by ring,abs_neg,abs_of_nonneg (by linarith [v.positive])]

/-- A finite positive segment catalog gives a positive minimum for the next
step's bins, including the case in which there are no charged segments. -/
theorem minimum_length {V : Set (SegmentType I)} (hv : V.Finite) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ d (x y : SurfaceHost I (d+1)) v, v ∈ V → Realizes x y v.ends → μ ≤ dist x y := by
  let s := insert (1 : ℝ) (hv.toFinset.image fun v => 2*v.radius)
  have hn : s.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  refine ⟨s.min' hn,?_,?_⟩
  · have h := Finset.min'_mem s hn
    rcases Finset.mem_insert.mp h with h | h
    · rw [h]; norm_num
    · obtain ⟨v,_,h⟩ := Finset.mem_image.mp h
      rw [← h]; linarith only [v.positive]
  · intro d x y v h hxy
    obtain ⟨_,_,_,hd⟩ := hxy
    rw [← hd,v.distance_ends]
    exact Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (hv.mem_toFinset.mpr h)))

/-- Actual output widths do not affect the uniform geometric length bound.
Old endpoints may live in any quotient admitting the indicated local lifts. -/
theorem uniform_wire_length (e : PaidIdentity K D m) (pat : Pattern I D) (L δ : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {Q : Type*} [PseudoMetricSpace Q] {P : Type*} {bits : P → ℕ}
      {A : Type} [Fintype A] (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
      (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
      (g : CombiningStep.Placement (m := m) p bin perm I Q) (q : CombiningStep.Counts e p bin perm)
      (code : A → Fin pat.bins), (∀ a, g.chart a = pat.chart (code a)) →
      (∀ c, (bin c).isSome = true → dist (g.old (p.layout.src c)) (g.old (p.layout.dst c)) ≤ L) →
      (∀ a u, dist (g.lift a u) ((g.chart a).atTerminal ((SeedIntervals.bundle p.layout bin perm m positive a).terminal u)) ≤ δ) →
      ∀ c, CombiningStep.postMask p bin perm e positive q c = true →
        let N := CombiningStep.physical p bin perm e positive q
        let z := g.postSites p bin perm e positive q
        dist (z (N.src c)) (z (N.dst c)) ≤ R := by
  let inner := fun u : Fin pat.bins × BankSite e => (pat.chart u.1).atSite (bankPosition e u.2)
  let term := fun u : Fin pat.bins × (Fin D × Bool) => (pat.chart u.1).atTerminal u.2
  let window := (range inner) ∪ (range term)
  have hw : window.Finite := (finite_range inner).union (finite_range term)
  obtain ⟨C,hC⟩ := ((hw.prod hw).image (fun z => dist z.1 z.2)).bddAbove
  have bound {x y} (hx : x ∈ window) (hy : y ∈ window) : dist x y ≤ C := hC ⟨(x,y),⟨hx,hy⟩,rfl⟩
  let R := max (max 0 L) (max C (δ+C))
  have hR : 0 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨R,hR,?_⟩
  intro Q _ P bits A _ p bin perm positive g q code hcharts hret hnear
  let t := SeedIntervals.partition p.layout bin perm m
  let b := SeedIntervals.bundle p.layout bin perm m positive
  let j := SeedIntervals.blocks p.layout bin perm m
  let G := seedNetwork e j (p := CombiningStep.pieces (m := m) p bin perm) t b q
  let up := fun a v => (g.chart a).atSite ((G a).position v)
  let down := fun a v => g.project a (up a v)
  have hin (a : A) (v : (G a).Site) : up a v ∈ window := by
    left
    exact ⟨(code a,(v : BankSite e)),congrArg₂ SeedChart.atSite (hcharts a).symm
      (profile_position e (j a) (q a).val v).symm⟩
  apply t.edge_bound G g.old down (fun c => (bin c.1).isSome)
  · intro c hc
    exact (hret _ hc).trans ((le_max_right _ _).trans (le_max_left _ _))
  · intro a k
    rw [← g.projects a k]
    refine (g.nonexpanding a _ _).trans ?_
    let mid := (g.chart a).atTerminal ((b a).terminal k)
    have hmid : mid ∈ window := Or.inr ⟨(code a,(b a).terminal k),
      congrArg (fun c : SeedChart I D => c.atTerminal ((b a).terminal k)) (hcharts a).symm⟩
    have hdist := dist_triangle (g.lift a k) mid (up a ((G a).attach k))
    exact (hdist.trans (add_le_add (hnear _ _) (bound hmid (hin _ _)))).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · intro a c
    exact (g.nonexpanding a _ _).trans ((bound (hin a ((G a).src c)) (hin a ((G a).dst c))).trans
      ((le_max_left _ _).trans (le_max_right _ _)))

end Catalog
end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedLiveCuts

/-! # Boolean interval clipping on the physical sparse cable table

On an occupied charged cable, all inputs come from actual sort-and-scan circuits. On an
uncharged cable the same fragment uses its full-width tail. Virtual holes can contain
arbitrary old words. They impose no predicate on the other rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CutCircuit

open Crossing Shortening Shortening.SeedIntervals ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin
open scoped Classical

private abbrev Stage (σ : Type*) (D M w : ℕ) := σ ⊕ ((Fin M × Fin w) ⊕ (Fin M × (Band D × Bool) × Fin w))

private def inputFormula {σ : Type*} {D M k w : ℕ} (p : PublicPopulation.Pins (Fin M) σ k w)
    (z : (Fin M × Band D) × Input × Fin w) : Expr (Stage σ D M w) :=
  let u := z.1.1
  let b := z.1.2
  let j := z.2.2
  let width := StatementCircuit.Expr.input (.inl (p.width u j))
  let active := StatementCircuit.Expr.input (.inl (p.active u))
  match z.2.1 with
  | .width => width
  | .start => .and active (.input (.inr (.inl (u,j))))
  | .lo => .and active (.input (.inr (.inr (u,(b,false),j))))
  | .hi => mux active (.input (.inr (.inr (u,(b,true),j))))
      (if b.isNone then width else .const false)

private theorem formula_size {σ : Type*} {D M k w : ℕ} (p : PublicPopulation.Pins (Fin M) σ k w)
    (z : (Fin M × Band D) × Input × Fin w) : (inputFormula p z).size ≤ 12 := by
  rcases z with ⟨⟨u,b⟩, f,j⟩
  cases f <;> cases b <;> simp [inputFormula,mux,StatementCircuit.Expr.size]

private theorem zeroValue (w : ℕ) : value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [value,ih]

/-- One computed layout of all old band starts, spans and matched ordinals. The same layout
works for every geometric network represented by the raw words and any previous history. -/
theorem live_cut_frames (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C e : ℕ, ∀ (M k w : ℕ) {A : Type} {σ : Type*} [Fintype A] [Fintype σ]
      (p : PublicPopulation.Pins (Fin M) σ k w) (code : A ↪ Fin (2^k)) (perm : Fin D → Equiv.Perm A),
      ∃ f : Frame σ ((Fin M × Band D) × Result × Fin w),
        f.size ≤ (PublicPopulation.offsets p).size +
          PoolCircuit.scatterCost (Fintype.card A) M D C e k w +
          M*Fintype.card (Band D)*(48*w) + 1 + M*Fintype.card (Band D)*(3300*(w+1)^2) ∧
        ∀ {P : Type*} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option A)
          (slot : N.Edge ↪ Fin M) (x : σ → Bool),
          PublicPopulation.Represents p N bin slot code x → (∀ a, count N bin a < 2^w) →
          (∀ c, value (x ∘ p.width (slot c)) = N.width c) →
          ∀ c b r, value (fun j => f.eval x ((slot c,b),r,j)) =
            r.read (liveDescriptor N slot bin perm m (fun a => (code a).val) c b) := by
  obtain ⟨C,e,sc⟩ := PoolCircuit.scatter_frames D m hm
  refine ⟨C,e,fun M k w A σ _ _ p code perm => ?_⟩
  obtain ⟨bounds,hb,eb⟩ := sc k w p code perm
  let joined := parallelFrame (Frame.initial (id : σ → σ)) (parallelFrame (PublicPopulation.offsets p) bounds)
  let inputs := joined.step (inputFormula (D := D) p)
  obtain ⟨f,hf,ef⟩ := exists_local_cutFrame w inputs
  refine ⟨f,?_,?_⟩
  · have hi := Frame.step_size_le joined (inputFormula (D := D) p) 12 (formula_size p)
    have hcard : Fintype.card Input = 4 := by decide
    simp only [Fintype.card_prod,Fintype.card_fin,hcard,joined,parallelFrame_size,Frame.initial_size,zero_add] at hi
    simp only [Fintype.card_prod,Fintype.card_fin] at hf hb
    change inputs.size ≤ _ at hi
    calc
      _ ≤ inputs.size + 1 + M*Fintype.card (Band D)*(3300*(w+1)^2) := hf
      _ ≤ ((PublicPopulation.offsets p).size + PoolCircuit.scatterCost (Fintype.card A) M D C e k w +
            ((M*Fintype.card (Band D))*(4*w))*12) + 1 + M*Fintype.card (Band D)*(3300*(w+1)^2) :=
        Nat.add_le_add_right (Nat.add_le_add_right (hi.trans (by omega)) _) _
      _ = _ := by ring
  · intro P bits N bin slot x hx fits widths c b r
    let L := Names.denseLayout N slot
    let dense := denseBin N slot bin
    let q := Names.denseSlot N slot c
    let d := liveDescriptor N slot bin perm m (fun a => (code a).val) c b
    have hc : L.width q = N.width c := Names.width_slot N _ _ c
    have hroom := live_fits N slot bin perm m w (fun a => (code a).val) fits c
      ((widths c).symm ▸ value_lt _) b
    apply ef x (slot c,b) d _ hroom.1 hroom.2.1 hroom.2.2 r
    intro field
    cases ha : bin c with
    | none =>
      have inactive : x (p.active (slot c)) = false := (hx.active c).trans (ha ▸ rfl)
      have hfr : d = frozenDescriptor L 0 q b := live_frozen N slot bin perm m _ c ha b
      rw [hfr]
      cases field <;> cases b <;>
        simp [inputs,Frame.step_eval,joined,inputFormula,mux_eval,StatementCircuit.Expr.eval,
          inactive,Input.read,frozenDescriptor,zeroValue]
      all_goals exact (widths c).trans hc.symm
    | some a =>
      have active : x (p.active (slot c)) = true := (hx.active c).trans (ha ▸ rfl)
      have hdense : PublicPopulation.Represents p L dense (denseRows N slot) code x :=
        dense_represents N slot bin p code x hx
      have hd (a : A) : count L dense a < 2^w := (dense_count N slot bin a).trans_lt (fits a)
      have hlabel : dense q = some a := by simpa only [dense,q,denseBin,Function.comp_apply,Equiv.symm_apply_apply] using ha
      have hrow : denseRows N slot q = slot c := by simp [denseRows,q]
      have hget (t : Bool) := eb L dense (denseRows N slot) x hdense hd q a hlabel b t
      rw [hrow] at hget
      have hoff := PublicPopulation.offsets_dense p N bin slot code x hx fits c a ha
      have hfr := live_charged N slot bin perm m (fun a => (code a).val) c a ha b
      change value _ = field.read (liveDescriptor N slot bin perm m _ c b)
      rw [hfr]
      cases field <;>
        simp only [inputs,Frame.step_eval,joined,inputFormula,mux_eval,StatementCircuit.Expr.eval,
          parallelFrame_eval_inl,parallelFrame_eval_inr,Frame.initial_eval,id_eq,active,
          Bool.true_and,ite_true,Input.read,descriptor]
      · exact hoff
      · exact (widths c).trans hc.symm
      · exact hget false
      · exact hget true

end Packing.CutCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckPackBanks

/-!
# The two count banks supplied to deck refinement

The prior tile counts pass through on the first channel. A shared one-hot
motion label selects a complete candidate bank for the second channel.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame Expr)
open BinPackingGames.Foundations.Complexity.CookLevin
open PackedDeckCandidate

/-- Count arrays, updated mean numerators, and one-hot finite motion label. -/
abbrev ChoicePins (B : Type*) (q l m w : ℕ) := Input B (Fin q → Deck l) m w ⊕ Fin m

private def bankExpr (B : Type*) (q l m w : ℕ) (p : CountBits B q l w) : Expr (ChoicePins B q l m w) :=
  if p.1 then PackedChoiceMux.read Sum.inr (fun j => .inl (.inl (some j,p.2))) else .input (.inl (.inl (none,p.2)))

/-- Realize the choice of a complete candidate array in parallel, one
short multiplexer per selected output bit. -/
noncomputable def packBanks (B : Type*) [Fintype B] (q l m w : ℕ) :
    Frame (ChoicePins B q l m w) (CountBits B q l w) := (Frame.initial id).step (bankExpr B q l m w)

theorem packBanks_size (B : Type*) [Fintype B] (q l m w : ℕ) :
    (packBanks B q l m w).size ≤ Fintype.card (CountBits B q l w)*(4*m+1) := by
  apply (Frame.step_size_le _ _ (4*m+1) ?_).trans_eq (Nat.zero_add _)
  intro p
  unfold bankExpr
  split
  · exact PackedChoiceMux.read_size _ _
  · change 1 ≤ 4*m+1
    omega

/-- The two physical count words exposed by the selected motion. -/
def bankWord {B : Type*} {q l m w : ℕ} (x : Input B (Fin q → Deck l) m w → Bool)
    (j : Fin m) (p : CountBits B q l w) := x (.inl (if p.1 then some j else none,p.2))

theorem packBanks_eval {B : Type*} [Fintype B] {q l m w : ℕ} (y : ChoicePins B q l m w → Bool)
    (x : Input B (Fin q → Deck l) m w → Bool) (j : Fin m)
    (hraw : ∀ p, y (.inl (.inl p)) = x (.inl p)) (hflag : ∀ i, y (.inr i) = true ↔ i=j) :
    (packBanks B q l m w).eval y = bankWord x j := by
  have hid : (Frame.initial id).eval y = y := funext (Frame.initial_eval id y)
  funext p
  rcases p with ⟨s,tail⟩
  cases s <;> simp [packBanks,bankExpr,bankWord,hid,StatementCircuit.Expr.eval,
    PackedChoiceMux.read_eval _ _ y j hflag,hraw]

@[simp] theorem physicalCount_bankWord {B : Type*} {q l m w : ℕ}
    (x : Input B (Fin q → Deck l) m w → Bool) (j : Fin m) (s : Bool) (b : B) (g : Fin q → Deck l) :
    physicalCount (bankWord x j) s b g = inputCounts x (if s then some j else none) b g := rfl

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellAddressLength

/-! # Length of padded binary address descriptors

Address literals occupy binary fields and de Bruijn indices occupy unary fields. The bound
therefore measures the numerical magnitude of a lexical index separately from the binary
length of an arbitrary literal. Padding depends only on the fixed arithmetic depth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- The largest lexical index stored as a unary field of an address expression. -/
def NatExpr.lexical : NatExpr → ℕ
  | .lit _ => 0
  | .index i => i
  | .add a b | .mul a b | .sub a b => max a.lexical b.lexical

/-- The largest lexical index referenced anywhere in a compact command tree. -/
def Stmt.lexical : Stmt → ℕ
  | .nil | .fixed _ => 0
  | .read a => a.lexical
  | .bit a b => max a.lexical b.lexical
  | .seq s t => max s.lexical t.lexical
  | .loop a s => max a.lexical s.lexical
  | .ifEq a b s t => max (max a.lexical b.lexical) (max s.lexical t.lexical)

/-- Sequencing arbitrarily many commands with bounded lexical indices preserves the bound. -/
theorem sequence_lexical_le (xs : List Stmt) {k : ℕ} (h : ∀ s ∈ xs, s.lexical ≤ k) :
    (sequence xs).lexical ≤ k := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons s xs ih => exact max_le (h _ List.mem_cons_self) (ih (fun t ht => h _ (.tail _ ht)))

end CellSparse

namespace CellMacro.Address

open CellSparse RationalHitting.StackLanguage
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0107 (fields children)

private theorem header_length (e : NatExpr) :
    (Coding.code (fields e)).length ≤ 10 + 2*e.field.size + e.lexical := by
  have hb (b : Bool) : (Coding.code b).length = 1 := rfl
  cases e <;> simp [fields, NatExpr.field, NatExpr.lexical, hb, ← Nat.size_eq_bits_len] <;> omega

private theorem bounds_children (e : NatExpr) :
    ((children e).1.field ≤ e.field ∧ (children e).1.lexical ≤ e.lexical) ∧
    ((children e).2.field ≤ e.field ∧ (children e).2.lexical ≤ e.lexical) := by
  cases e <;> simp [children, NatExpr.field, NatExpr.lexical]

private theorem pack_length_rec (d : ℕ) (e : NatExpr) (M J : ℕ) (he : e.field ≤ M) (hj : e.lexical ≤ J) :
    (Coding.code (pack d e)).length ≤ 64^(d+1)*(1+M.size+J) := by
  have hu := (header_length e).trans (show 10+2*e.field.size+e.lexical ≤ 10+2*M.size+J by
    have := Nat.size_le_size he; omega)
  induction d generalizing e with
  | zero => change (Coding.code (fields e)).length ≤ 64*(1+M.size+J); omega
  | succ d ih =>
    obtain ⟨⟨fl,jl⟩,fr,jr⟩ := bounds_children e
    have hl := ih (children e).1 (fl.trans he) (jl.trans hj) ((header_length _).trans (by
      have := Nat.size_le_size (fl.trans he); omega))
    have hr := ih (children e).2 (fr.trans he) (jr.trans hj) ((header_length _).trans (by
      have := Nat.size_le_size (fr.trans he); omega))
    change (Coding.code (fields e, pack d (children e).1, pack d (children e).2)).length ≤ _
    simp only [prod_code_length] at hu
    simp only [prod_code_length, pow_succ (64 : ℕ) (d+1)]
    have hp : 1 ≤ 64^(d+1) := Nat.one_le_pow _ _ (by decide)
    have hbase := Nat.mul_le_mul_right (1+M.size+J) hp
    rw [Nat.one_mul] at hbase
    rw [Nat.mul_right_comm (64^(d+1)) 64 (1+M.size+J)]
    omega

/-- Fixed-depth encoding size is linear in the binary literal width and numerical
lexical index. Both children, including the zero padding at leaves, are accounted for. -/
theorem pack_length (d : ℕ) (e : NatExpr) :
    (Coding.code (pack d e)).length ≤ 64^(d+1)*(1+e.field.size+e.lexical) :=
  pack_length_rec d e _ _ le_rfl le_rfl

end CellMacro.Address

namespace CellMacro.Generator

open CellSparse

/-- Testing equality does not increase the largest referenced lexical index. -/
@[simp] theorem difference_lexical (a b : NatExpr) :
    (difference a b).lexical = max a.lexical b.lexical := by simp [difference, NatExpr.lexical, max_comm]

/-- Testing equality preserves the largest numerical field. -/
@[simp] theorem difference_field (a b : NatExpr) :
    (difference a b).field = max a.field b.field := by simp [difference, NatExpr.field, max_comm]

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellGeneratorWire

/-! # Compact private serialization and dynamic charges of sparse command generators

Sequences concatenate records. A loop contains its bound and one stored body. Branch records
store both alternatives while the execution charge visits only the chosen one. Fixed reads
are encoded as binary literal addresses and converted to unary only inside the private call.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open CellSparse RationalHitting.StackLanguage

/-- An encoded address node in a compact private record. -/
def exprBits (d : ℕ) (e : NatExpr) := Coding.code (Address.pack d e)

/-- A compact command record sequence, prior to record framing. -/
def wire (d : ℕ) : Stmt → List (List Bool)
  | .nil => []
  | .seq a b => wire d a ++ wire d b
  | .fixed (.read k) => [[false,false,true] ++ exprBits d (.lit k)]
  | .fixed o => [[false,false,false] ++ o.bits]
  | .read e => [[false,false,true] ++ exprBits d e]
  | .bit v i => [[false,true] ++ Coding.code (Address.pack d v,Address.pack d i)]
  | .loop e b => [[true,false] ++ Loop.payload (exprBits d e) (records (wire d b))]
  | .ifEq a b y n => [[true,true] ++ branchPayload (exprBits d (difference a b))
      (records (wire d y)) (records (wire d n))]

/-- The actual compact generator argument at the outer RAM/private-tape boundary. -/
def serialized (d : ℕ) (s : Stmt) : List Bool := records (wire d s)

/-- A command's compact input, its actual generated instruction bits, and an upper bound
on the native stack work of this invocation of the installed command handler. -/
structure Job where
  /-- One compact command payload. -/
  input : List Bool
  /-- The chronological elementary instruction bits generated by this invocation. -/
  output : List Bool
  /-- Time of the command handler before including the outer record scan. -/
  ticks : ℕ

/-- Charge of a sparse list of command invocations, including input record framing. -/
def scanCost (js : List Job) : ℕ :=
  (js.map (fun j => 2*(7*j.input.length+10)+j.ticks+1)).sum+1

/-- Dynamic time bounds of the two fixed binary expression procedures. -/
structure Clocks where
  /-- Evaluate one expression on the lexical environment. -/
  expr : NatExpr → List ℕ → ℕ
  /-- Extract one binary digit at an expression-specified offset. -/
  bit : NatExpr → NatExpr → List ℕ → ℕ

private def fixedJob (o : Op) : Job :=
  ⟨[false,false,false] ++ o.bits, o.bits, 3+4*o.bits.length+2⟩

private def readJob (cl : Clocks) (d : ℕ) (e : NatExpr) (env : List ℕ) : Job :=
  let n := e.eval env
  ⟨[false,false,true] ++ exprBits d e, (Op.read n).bits,
    3+cl.expr e env + (7*n+8)*n.bits.length+4*n+9⟩

/-- Dynamic account of the private visits to a sparse program. It is a cost specification;
the tape input is always the compact `serialized` representation. -/
def jobs (cl : Clocks) (d : ℕ) : Stmt → List ℕ → List Job
  | .nil, _ => []
  | .seq a b, env => jobs cl d a env ++ jobs cl d b env
  | .fixed (.read k), env => [readJob cl d (.lit k) env]
  | .fixed o, _ => [fixedJob o]
  | .read a, env => [readJob cl d a env]
  | .bit v i, env => [⟨[false,true] ++ Coding.code (Address.pack d v, Address.pack d i),
      (Op.literal ((v.eval env).testBit (i.eval env))).bits, 2 + cl.bit v i env⟩]
  | .loop a b, env =>
    let e := exprBits d a
    let body := serialized d b
    let n := a.eval env
    [⟨[true,false] ++ Loop.payload e body, stream ((Stmt.loop a b).expand env),
      2+Loop.overheadDispatch e body n+cl.expr a env+
        Loop.sweepCost body (Coding.code env) (fun i => scanCost (jobs cl d b (i::env))) 0 n⟩]
  | .ifEq a b y n, env =>
    let e := difference a b
    let yes := serialized d y
    let no := serialized d n
    let c := if a.eval env = b.eval env then scanCost (jobs cl d y env) else scanCost (jobs cl d n env)
    [⟨[true,true] ++ branchPayload (exprBits d e) yes no, stream ((Stmt.ifEq a b y n).expand env),
      2+cl.expr e env+c+Branch.overhead (exprBits d e) yes no (e.eval env).bits⟩]

/-- Runtime counters change the expansion and costs, while the sparse description depends
only on the input generator. -/
theorem job_inputs (cl : Clocks) (d : ℕ) (s : Stmt) (env : List ℕ) :
    (jobs cl d s env).map Job.input = wire d s := by
  induction s generalizing env with
  | fixed o => cases o <;> rfl
  | seq a b iha ihb => simp [jobs,wire,iha,ihb]
  | _ => rfl

/-- The chronological concatenation of dynamic command outputs is the full emitted bytecode. -/
theorem job_outputs (cl : Clocks) (d : ℕ) (s : Stmt) (env : List ℕ) :
    (jobs cl d s env).flatMap Job.output = stream (s.expand env) := by
  induction s generalizing env with
  | fixed o => cases o <;> simp [jobs,readJob,fixedJob,stream,Stmt.expand,NatExpr.eval]
  | seq a b iha ihb => simp [jobs,Stmt.expand,iha,ihb,stream]
  | loop | ifEq => simp [jobs]
  | nil | read | bit => simp [jobs,readJob,Stmt.expand,stream]

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellGadgetRowsCompact

/-! # Static descriptor costs for the reported subtotals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

namespace Gadget

/-- The one-hot rectangle and its copy loops remain symbolic; a subtotal row has one
static box scan plus a linear number of nodes in the binary output width. -/
theorem row_mass_le (D : Directory) (id : ℕ) (bits : List ℕ) {S : ℕ}
    (h : (sweep (stepBody D.visitCount ((D.visitCount+1)^2) id) D.blocks 0).mass ≤ S) :
    (row D id bits).mass ≤ S + 999*(bits.length+1) := by
  rw [row,mass_localFlags]
  have hi := Prefix.initGen_mass_le 0 D.visitCount
  have hf := finishCount_mass_le 0 ((D.visitCount+1)^2) D.visitCount bits
  simp only [checker,Stmt.mass,← pow_two]
  omega

private theorem init_field {cap B : ℕ} (hc : cap+1 ≤ B) (hB : 2 ≤ B) :
    (Prefix.initGen 0 cap).field ≤ B := by
  let t := Prefix.flagTerm 0 cap (.lit 0) (.index 0)
  have h : t.Fields B := by simp [t,Prefix.flagTerm,Term.Fields,NatExpr.field,hc]
  change max (cap+1) (max (max 0 0) (max t.guard.field t.not.guard.field)) ≤ B
  apply max_le hc (max_le (by simp) ?_)
  exact max_le (Term.guard_field_le _ h (by change 1 ≤ B; omega)) (Term.guard_field_le _ h hB)

/-- Field widths for a single subtotal scan, including the quadratic flag offset. -/
theorem row_field_le (D : Directory) (id : ℕ) (bits : List ℕ) {M : ℕ}
    (hc : D.visitCount ≤ M) (hb : bits.length ≤ M) (ha : ∀ a ∈ bits, a ≤ M)
    (hscan : (sweep (stepBody D.visitCount ((D.visitCount+1)^2) id) D.blocks 0).field ≤ 10000*(M+2)^3) :
    (row D id bits).field ≤ 10000*(M+2)^3 := by
  let B := 10000*(M+2)^3
  have hdim : 16*M+20+(M+1)^2 ≤ B := by
    dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have haux : (D.visitCount+1)^2 ≤ (M+1)^2 := by gcongr
  rw [row,field_localFlags]
  simp only [checker,Stmt.field,← pow_two]
  apply max_le (haux.trans (by omega)) (max_le (init_field (by omega) (by omega)) (max_le hscan ?_))
  exact finishCount_field_le 0 _ _ _ (Nat.zero_le _) (by omega) (fun a h => by have := ha a h; omega) (by omega)

end Gadget

/-- Total number of digits explicitly named in all binary gadget reports. -/
def Directory.reportWidth (D : Directory) : ℕ := (D.reportedCounts.map List.length).sum

private theorem sum_zip_le {α : Type} (xs : List α) (f : α × ℕ → ℕ) (w : α → ℕ)
    (S : ℕ) (h : ∀ z ∈ xs.zipIdx, f z ≤ S + 999*(w z.1+1)) :
    (xs.zipIdx.map f).sum ≤ xs.length*S + 999*((xs.map w).sum + xs.length) := by
  have hh (ys : List (α × ℕ)) (hf : ∀ z ∈ ys, f z ≤ S+999*(w z.1+1)) :
      (ys.map f).sum ≤ ys.length*S + 999*((ys.map (w ∘ Prod.fst)).sum + ys.length) := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have h₁ := hf y List.mem_cons_self
      have h₂ := ih (fun z hz => hf z (.tail _ hz))
      simp only [List.map_cons,List.sum_cons,Function.comp_apply,List.length_cons]
      rw [Nat.succ_mul ys.length S]
      omega
  have eq : xs.zipIdx.map (w ∘ Prod.fst) = xs.map w := by rw [← List.map_map,List.zipIdx_map_fst]
  simpa only [List.length_zipIdx,eq] using hh _ h

/-- Each ID incurs one static scan; the final comparisons also account for the
sum of the named report widths, without padding them to the maximum width. -/
theorem Directory.subtotalGuards_mass_le (D : Directory) (S : ℕ)
    (h : ∀ id, (sweep (Gadget.stepBody D.visitCount ((D.visitCount+1)^2) id) D.blocks 0).mass ≤ S) :
    D.subtotalGuards.mass ≤ D.reportedCounts.length*S + 1000*(D.reportWidth + D.reportedCounts.length+1) := by
  rw [subtotalGuards,mass_sequence,List.length_map,List.length_zipIdx,List.map_map]
  have bound := sum_zip_le D.reportedCounts (fun z => (Gadget.row D z.2 z.1).mass) List.length S
    (fun z _ => Gadget.row_mass_le D z.2 z.1 (h z.2))
  change _ ≤ _ + 1000*((D.reportedCounts.map List.length).sum + D.reportedCounts.length+1)
  exact (Nat.add_le_add_right (Nat.add_le_add_left bound _) _).trans (by omega)

/-- All report rows use the same numeric scale as their one-copy factor scans. -/
theorem Directory.subtotalGuards_field_le (D : Directory) {M : ℕ} (hc : D.visitCount ≤ M)
    (hb : ∀ bits ∈ D.reportedCounts, bits.length ≤ M ∧ ∀ a ∈ bits, a ≤ M)
    (hscan : ∀ id, (sweep (Gadget.stepBody D.visitCount ((D.visitCount+1)^2) id) D.blocks 0).field ≤
      10000*(M+2)^3) : D.subtotalGuards.field ≤ 10000*(M+2)^3 := by
  apply field_sequence_le
  intro t ht
  obtain ⟨⟨bits,id⟩,hi,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hl,ha⟩ := hb bits (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hi))
  exact Gadget.row_field_le _ _ _ hc hl ha (hscan id)

end CellSparse

end BorderVNP
end Computability
end OAI

end
