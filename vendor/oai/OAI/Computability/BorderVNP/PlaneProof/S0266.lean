module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0255
public import OAI.Computability.BorderVNP.PlaneProof.S0215
public import OAI.Computability.BorderVNP.PlaneProof.S0026
public import OAI.Computability.BorderVNP.PlaneProof.S0238
public import OAI.Computability.BorderVNP.PlaneProof.S0247
public import OAI.Computability.BorderVNP.PlaneProof.S0187
public import OAI.Computability.BorderVNP.PlaneProof.S0175
public import OAI.Computability.BorderVNP.PlaneProof.S0200
public import OAI.Computability.BorderVNP.PlaneProof.S0208
public import OAI.Computability.BorderVNP.PlaneProof.S0186
public import OAI.Computability.BorderVNP.PlaneProof.S0234
public import OAI.Computability.BorderVNP.PlaneProof.S0240

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TransmissionJointGeometry

/-! # Fitting the joint signed processor, wide geometry and private half-tail -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM TeamScales Filter Packing
open GeometryAdviceRate (stripeWidth packetWords)

/-- The large batch reads the small scalar packet from the single designated bit in
each processor. It needs no second wide boot stripe. -/
def emptyBoot (offset : ℕ) : GeometryAdvice.Stripe := ⟨offset,0,0,0⟩

/-- The shared geometry occupies at most one eighth of the literal starting at one
quarter. The dense pointer is independent of the bit positions in the input. -/
def geometryStripe (literal bits r dense words : ℕ) : GeometryAdvice.Stripe :=
  ⟨literal/4,stripeWidth bits r,dense,words⟩

/-- The source and destination capacities hold together for the actual physical
program, all its native interior slots, the serialized geometry and every private
site description. A single choice of the growth exponent works for arbitrary fixed
description and runtime constants. -/
theorem eventually_joint_geometry (E D : ℕ) {α τ ξ : ℝ}
    (ha : 0 < α) (hsmall : α < 1/1000) (ht : 0 < τ) (hts : τ < α/100) (hx : 0 < ξ) (hxa : ξ ≤ α) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ (A B : ℝ), 0 ≤ A → 0 ≤ B →
      ∀ {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
        (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g),
      ∀ᶠ n : ℕ in atTop, ∀ (r other K V dB original gates u o b dense : ℕ)
        (L : Packing.Directory.Layout),
        1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ b → gates ≤ 4*original →
        ((original+u+o*b:ℕ):ℝ) ≤ A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^D →
        ((V*dB:ℕ):ℝ) ≤ B*volume τ r n*(logWidth r n:ℝ)^D →
        (dB:ℝ) ≤ B*(logWidth r n:ℝ)^D → L.literal = literal α n →
        let W := logWidth r n^(E+1)
        let start := freeStart P lib r W n
        let words := packetWords gates u o b
        let bits := words*W
        let stripe := geometryStripe L.literal bits r dense words
        SiteGeometry P lib α ξ r n other W (Wires.sortExponent (block ξ n)) ∧
          JointRoom L start (siteFree P lib α r W n) (emptyBoot start) stripe ∧
          bits ≤ r*stripe.width ∧ GeometryAdviceRate.ticks gates u o b W + bits ≤ r*width n (95/100:ℝ) ∧
          dB ≤ L.literal/2 ∧ K^epochs τ n*V*dB ≤ teams α τ K n*r*(L.literal/2) := by
  obtain ⟨ωs,hs,site⟩ := eventually_siteGeometry E (by linarith : α < 3) hx (by linarith) hxa
  obtain ⟨ωg,hg,geom⟩ := GeometryAdviceRate.eventually_fits D (E+1) (by linarith : (95/100:ℝ) < 1-α/3)
  obtain ⟨ωt,ht',tails⟩ := eventually_private_directory_fits ha hsmall ht hts D
  obtain ⟨ωd,hd,desc⟩ := exists_polylog_budget D (by norm_num : (0:ℝ) < 1/2)
  let ω := min (min ωs ωg) (min ωt ωd)
  refine ⟨ω, lt_min (lt_min hs hg) (lt_min ht' hd), fun A B hA hB pc reg k routines m g Q Γ _ P lib => ?_⟩
  have grow := eventually_le_rounded_width (by linarith : (1/2:ℝ) < 1-α/3) (by linarith : 0 < 1-α/3)
    (by norm_num : (0:ℝ) < 1/2) B
  filter_upwards [site P lib,geom A 1 hA (by norm_num) (TeamSite.Processor.machine P lib) k reg,
    tails B hB,desc,grow,eventually_ge_atTop 1] with n ns ng nt nd nc hn
  intro r other K V dB original gates u o b dense L hr up hb hgate size data single lit W start words bits stripe
  have bound {z : ℝ} (hz : ω ≤ z) := admissible_smaller hn hz up
  have hw : (W:ℝ) ≤ 1*(logWidth r n:ℝ)^(E+1) := by dsimp [W]; norm_cast; omega
  have s := ns r hr (bound ((min_le_left ..).trans (min_le_left ..))) other
  obtain ⟨time,head,cap,_,ends⟩ := ng r original gates u o b W hr (bound ((min_le_left ..).trans (min_le_right ..)))
    hb hgate size hw
  have priv := nt r K V dB hr (bound ((min_le_right ..).trans (min_le_left ..))) data
  have hdB := single.trans ((mul_le_mul_of_nonneg_left
    (nd r hr (bound ((min_le_right ..).trans (min_le_right ..)))) hB).trans nc)
  have twice : 2*dB ≤ L.literal := by
    rw [lit]
    change 2*dB ≤ width n (1-α/3)
    exact_mod_cast (show 2*(dB:ℝ) ≤ (width n (1-α/3):ℝ) by linarith)
  have hstart : start < L.literal/4 := lit ▸ ((freeStart_eq P lib n).trans_lt head)
  have last : stripe.offset+stripe.width ≤ L.literal-L.literal/2 := by
    dsimp [stripe,geometryStripe,bits,words]; rwa [lit]
  refine ⟨s,⟨?_,le_rfl,?_,last⟩,cap,time,by omega,lit ▸ priv⟩
  · change start+(literal α n-start) = L.literal
    rw [← lit]; omega
  · change start+0 ≤ L.literal/4
    omega

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchWiredWitnessValue

/-! # Contractions of the actual routed witness before the literal installation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {D q depth R r t pins link inner n g : ℕ} {Edge Gadget : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {state : Fin g}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {E : Type*} [CommRing E] (values : Gadget → E)

/-- Sum the actual privately conditioned routed terms, in the public graph of
this specific named witness. Only the team's physical interior variables are
summed in the resulting query polynomial. -/
theorem seed_value (y : (Fin r × Fin (publicWidth G)) → Bool) :
    (∑ z : W.Hidden position, (W.seedGrid position).value
      (fun v a x => interpret values (W.seedTags position z v a x)) (fun p _ => y p)) =
    MvPolynomial.map (Int.castRingHom E) (∑ int : Edge → Bool,
      ∏ j, labelQuery d state (fun l => readInput (Function.uncurry (source G)) y int (j,l))) := by
  have hv := sum_privateGrid_value (tags := W.fineTags) position W.route
    (fun _ => le_rfl) values (fun p _ => y p)
  refine (Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl).trans (hv.trans ?_)
  refine (BooleanLayout.powerTags_value (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) values y).trans ?_
  apply congrArg (MvPolynomial.map (Int.castRingHom E))
  let f := Function.uncurry (source G)
  refine (rewire_value f (verifier d W.trees) weightedPin BooleanLayout.powerWeight y).trans ?_
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro h _
  exact W.computes (fun j l => readInput f y h (j,l))

/-- The exact named witness, after plugging in the real per-team fields. -/
theorem seed_value_actual (team : Fin (R+1)) (pin : Fin pins → Bool) (ext : Exterior R r link → Bool) :
    (∑ z : W.Hidden position, (W.seedGrid position).value
      (fun v a x => interpret values (W.seedTags position z v a x)) (fun p _ => publicBits G team pin ext p)) =
    MvPolynomial.map (Int.castRingHom E) (∑ int : Edge → Bool, ∏ j, labelQuery d state (G.word pin ext int team j)) :=
  (W.seed_value position values _).trans (congrArg (MvPolynomial.map (Int.castRingHom E))
    (wired_queries_actual G d state team pin ext))

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenSiteExecution

/-!
# The execution underlying the physical site epoch

Keep the actual adaptive program, its measured steps and local record
bounds, the tensor-preserving input subdivisions, and the rounded terminal
histograms together. A single program at a given depth and external port
list acts on every possible tuple of input networks and site placements.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Cover Epoch Epoch.Round Adaptive Packing Catalog Filter
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ}

/-- The actual flat summands and site routes returned by a whole epoch on the
specified family of arbitrary valued input packs. -/
structure SiteExpansion {I P : Type} [Fintype I] {bits : P → ℕ} {k b inputDepth outputDepth : ℕ}
    (hk : 0 < k) (input : Fin (k^b) → Pack D P bits K) {L : ℝ}
    (route : ∀ i, SiteRoutes (input i) I inputDepth L) (weight E : ℝ) where
  /-- Number of attained complete joint histograms. -/
  terms : ℕ
  /-- The physical site packs indexed by the attained histograms. -/
  pack : Fin terms → Pack D (Fin (k^b) × P) (fun z => bits z.2) K
  /-- The actual surviving site moves at the lower level. -/
  routes : ∀ j, SiteRoutes (pack j) I outputDepth L
  /-- All entries of the original formal tensor are preserved. -/
  tensor : ∀ x, (parallelPacks input).tensor x = ∑ j, (pack j).tensor x
  /-- The width and incidence of every individual returned network obey (6.1). -/
  bound : ∀ j, (routes j).potential weight / (k:ℝ)^b ≤
    maximumLeaf (b := b) hk id (fun i => (route i).potential weight)/2 +
      E * Fintype.card (I → Deck (inputDepth+1))

/-- The physically selected program for this cover level and external slot list.
It is fixed before the tuple of input circuits and their field entries. -/
structure SiteMachine (path : StagePath b e (Cube D) h H ν) (C : Fin b → ℕ)
    (last high : ℕ) (hk : 0 < k) (P : Type) (bits : P → ℕ) where
  /-- Actual public histogram tree with the prepared site predicate at every node. -/
  F : Program (B := fun i => (path.pattern i).Bin) e (fun j (p : path.State P bits k last high j) => p.val)
  /-- Each chosen physical motion has its geometric and variance measurements. -/
  measured : ∀ i c, Nonempty (PlacedStep.Measurements (F.step i c) hk H ν
    (path.pattern i).meanFactor (path.pattern i).motionFactor)
  /-- The record factor applies to this same motion and all its actual profile outputs. -/
  records : ∀ i c, (F.step i c).RecordFactor e (C i)
  /-- A stored output is literally the sewn network on the selected branch. -/
  stored : ∀ i c q, (F.advance i c q).val = (F.step i c).result e q

variable {path : StagePath b e (Cube D) h H ν} {C : Fin b → ℕ} {last high : ℕ} {hk : 0 < k}
variable (machine : SiteMachine path C last high hk P bits)

/-- One actual input tuple, its equality subdivision, every true joint histogram,
and the final physical site move on that histogram. -/
structure SiteExecution [Fintype P] {low : ℕ} {L : ℝ}
    (hh : 0 < h) (input : Fin (k^b) → Pack D P bits K) (route : ∀ i, SiteRoutes (input i) (Cube D) high L)
    (weight E A Cout : ℝ) (cap : ℕ) where
  /-- The actual leaf states installed on the recursively nested external labels. -/
  flat : Fin (k^b) → path.State P bits k last high 0
  /-- Each stored leaf is the true geodesic equality subdivision of this routed network. -/
  initialSites : ∀ i, InitialSites (flat i).val L hh
  /-- Underlying algebraic input networks match the given tuple entry by entry. -/
  originalPack : ∀ i, (initialSites i).pack = input i
  /-- Reindexing the depth of the given sites preserves even their actual integral routing data. -/
  originalRoutes : ∀ i, HEq (initialSites i).routes (route i)
  /-- The selected site motion on each true terminal histogram before flattening. -/
  out : ∀ i : machine.F.Hist flat, SiteOutput (machine.F.terminal flat i) low L A Cout cap
  /-- Equation (6.1) for these very motions and terminal branches. -/
  bound : ∀ i, (out i).routes.potential weight / (k:ℝ)^b ≤
    maximumLeaf hk id (fun j => (route j).potential weight)/2 + E*Fintype.card (Cube D → Deck (high+1))
  /-- Equality on the original external port tuple, for the same histograms. -/
  tensor : ∀ x, (parallelPacks input).tensor x =
    ∑ i : machine.F.Hist flat, (flattenPack b (machine.F.terminal flat i).pack).tensor x

namespace SiteExecution

variable [Fintype P] {low : ℕ} {L weight E A Cout : ℝ} {cap : ℕ} {hh : 0 < h}
variable {input : Fin (k^b) → Pack D P bits K} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
variable {machine} (run : SiteExecution (low := low) machine hh input route weight E A Cout cap)

/-- Row-major finite enumeration of the actual adaptive histograms. -/
noncomputable def enum := (Fintype.equivFin (machine.F.Hist run.flat)).symm

/-- Forget the internal profiles while retaining the exact flat output packs and routes. -/
noncomputable def expansion : SiteExpansion (outputDepth := low) hk input route weight E where
  terms := Fintype.card (machine.F.Hist run.flat)
  pack j := flattenPack b (machine.F.terminal run.flat (run.enum j)).pack
  routes j := (run.out (run.enum j)).routes.flatten
  tensor x := (run.tensor x).trans (run.enum.sum_comp (fun i => (flattenPack b (machine.F.terminal run.flat i).pack).tensor x)).symm
  bound j := run.bound (run.enum j)

end SiteExecution

end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewPhysical

/-! # Sewing the actual partner fields on a compressed physical pack

An original processor input keeps its initial block number through the
history, although the host of that block moves and its sparse name may
change. A paired interval uses the two resulting stored vertices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening CellEntries TeamContraction ParseBatch
open scoped BigOperators Classical

variable {R r w link g D : ℕ} {P : Type}
    {N M : Network D P (fun _ => 1)} {physical : PublicPort R r w link ≃ P}

/-- The initial block of a fine public processor slot, in team-local order. -/
def rawBlock (g : ℕ) (p : PublicPort R r w link) : Fin (R+1) × ℕ :=
  (p.1, (p.2.1.val*(2*w+R*link) + p.2.2.val)/g)

/-- The real final vertex occupied by each original input block. -/
structure BlockHosts (N : Network D P (fun _ => 1)) (physical : PublicPort R r w link ≃ P) (g : ℕ) where
  /-- Vertex where the original team and block are read. -/
  host : Fin (R+1) × ℕ → N.Site
  attach : ∀ p, N.attach (physical p) = host (rawBlock g p)

/-- The initial block association persists under an actual retained-site map. -/
def BlockHosts.retained (h : BlockHosts N physical g) (s : Retains N M) : BlockHosts M physical g :=
  ⟨s.site ∘ h.host,fun p => (s.attach _).trans (congrArg s.site (h.attach p))⟩

/-- Actual live cable intervals, obtained by cutting each processor's
partner field at the site-block boundaries at both ends. -/
abbrev Cables (R r w link g : ℕ) :=
  Pieces (fieldStart (R := R) (r := r) w (2*w+R*link) link) g link

/-- Number of ordered bit positions in the physical cable interval. -/
abbrev cableWidth (c : Cables R r w link g) := pieceWidth _ _ c

/-- The exterior bit named by each physical cable and offset. -/
noncomputable def cableBits (R r w link g : ℕ) :
    (Σ c : Cables R r w link g, Fin (cableWidth c)) ≃ Exterior R r link :=
  (pieceBits _ g).trans (Equiv.prodAssoc _ _ _)

/-- This physical cable bit names the unordered team pair, the original
processor, and the increasing offset within that partner field. -/
theorem cableBits_at (c : Cables R r w link g) (j : Fin (cableWidth c)) :
    cableBits R r w link g ⟨c,j⟩ = (c.1.1,c.1.2,pieceOffset _ _ c j) := rfl

/-- The actual pairing at the terminal host, with literals and pins still free. -/
noncomputable def BlockHosts.bundle (h : BlockHosts N physical g) :
    Bundle N (FreePort R r w) (Cables R r w link g) cableWidth where
  ports := ((Equiv.sumCongr (Equiv.refl _) ((Equiv.refl Bool).prodCongr (cableBits R r w link g))).trans
    (publicPortEquiv R r w link)).trans physical
  endpoint c side := h.host (fieldBlock w (2*w+R*link) link g c side)
  atEnd c side j := by
    change N.attach (physical (publicPortEquiv R r w link
      (.inr (side,c.1.1,c.1.2,pieceOffset _ _ c j)))) = _
    rw [h.attach, publicPortEquiv_exterior, fieldBlock_bit w (2*w+R*link) link g c side j]
    simp only [rawBlock, Nat.add_assoc]

/-- Assigning the physical interval words is exactly assigning one Boolean
to each original exterior wire in the diagonal. -/
noncomputable def exteriorAssignments (R r w link g : ℕ) :
    (Exterior R r link → Bool) ≃ Ports (cableWidth (R := R) (r := r) (w := w) (link := link) (g := g)) :=
  ((cableBits R r w link g).symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.piCurry fun _ _ => Bool)

/-- Each bit of the resulting interval word reads the same global wire
assignment as the two physical ends. -/
theorem exteriorAssignments_at (ext : Exterior R r link → Bool) (c : Cables R r w link g)
    (j : Fin (cableWidth c)) :
    exteriorAssignments R r w link g ext c j = ext (cableBits R r w link g ⟨c,j⟩) := rfl

variable {t d inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    {physical : PublicPort R r (G.program.length+t) link ≃ P} (h : BlockHosts N physical g)

/-- The joined inputs, with the physical free literal and pin values, are
the actual prewired processor words at every public slot. -/
theorem physical_inputs (pin : Fin d → Bool) (ext : Exterior R r link → Bool) :
    h.bundle.joined (fun p _ => freeBits G pin p) (exteriorAssignments R r _ link g ext) =
      fun p _ => Prewire.publicBits G (physical.symm p).1 pin ext (physical.symm p).2 := by
  funext p j
  obtain ⟨s,rfl⟩ := h.bundle.ports.surjective p
  rw [Bundle.joined, Equiv.symm_apply_apply]
  let z := (Equiv.sumCongr (Equiv.refl (FreePort R r (G.program.length+t)))
    ((Equiv.refl Bool).prodCongr (cableBits R r (G.program.length+t) link g))) s
  change Bundle.slotValue _ _ s j =
    Prewire.publicBits G (physical.symm (physical (publicPortEquiv R r _ link z))).1 pin ext
      (physical.symm (physical (publicPortEquiv R r _ link z))).2
  rw [physical.symm_apply_apply, publicBits_at G pin ext z]
  cases s <;> rfl

/-- The contraction of this genuine post-sew network on the supplied
literals and pin equals the sum over the original physical exterior
variables, over any coefficient semiring. -/
theorem physical_value {S : Type*} [CommSemiring S] (T : N.Tables S) (pin : Fin d → Bool) :
    h.bundle.layout.value (h.bundle.tables T) (fun p _ => freeBits G pin p) =
      ∑ ext : Exterior R r link → Bool, N.value T
        (fun p _ => Prewire.publicBits G (physical.symm p).1 pin ext (physical.symm p).2) := by
  rw [h.bundle.value]
  let eqv := exteriorAssignments R r (G.program.length+t) link g
  apply Fintype.sum_equiv eqv.symm
  intro y
  exact congrArg (N.value T) ((congrArg (h.bundle.joined _) (eqv.apply_symm_apply y).symm).trans
    (physical_inputs G h pin (eqv.symm y)))

/-- The same physical sum retains the unary owners and the formal
parameter and gadget factors that the cube evaluator consumes. -/
theorem physical_tracked {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param] [CommSemiring E]
    {b : ℕ} (t0 : Tracked Team Param Gadget b N) (values : Gadget → E) (pin : Fin d → Bool) :
    ((h.bundle.tracked t0).valued values).tensor (fun p _ => freeBits G pin p) =
      ∑ ext : Exterior R r link → Bool, (t0.valued values).tensor
        (fun p _ => Prewire.publicBits G (physical.symm p).1 pin ext (physical.symm p).2) :=
  physical_value G h (t0.valued values).table pin

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFreeNetwork

/-! # The physically sewn pack with one free argument word per team and grid site

The immutable original processor ordinals give the lanes. The attained shortening
history supplies the receiving host. Every power use and every coefficient are
retained after replacing the individual free leaves by their grouped argument words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing CellEntries
open scoped Classical BigOperators

variable {D R r w link V g : ℕ} {P Cable : Type} [Fintype Cable] {width : Cable → ℕ}
    {N : Network D P (fun _ => 1)} (B : Bundle N (FreePort R r w) Cable width)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)

/-- Terminal grouped network in the physical team-major grid-site order. -/
abbrev Bundle.freeGroups (hosts : FreeBlock R V → N.Site) :=
  B.layout.packExternal (fun _ : FreeBlock R V => g) hosts

/-- A retained site carries precisely the same free processor bits as its original
grid-site interval. The paired exterior ends have already become cables. -/
theorem Bundle.free_aligned {N₀ : Network D P (fun _ => 1)} (ret : Retains N₀ N)
    (physical : PublicPort R r w link ≃ P) (hosts : FreeBlock R V → N₀.Site)
    (leaves : ∀ p, N₀.attach (physical p) = hosts (publicLane hg room p).1)
    (named : ∀ p, B.ports (.inl p) = physical (publicPortEquiv R r w link (.inl p))) :
    ∀ p, ret.site (hosts (freeLane hg room p).1) = B.layout.attach p := by
  intro p
  change ret.site (hosts (publicLane hg room (publicPortEquiv R r w link (.inl p))).1) = N.attach (B.ports (.inl p))
  rw [named,ret.attach,leaves]

/-- The native slot table may leave unaddressed exterior and tail lanes arbitrary.
Every supplied genuine bit has exactly its original selected value. -/
theorem readExternal_fill (input : FreePort R r w → Bool) (unused : (Σ _ : FreeBlock R V, Fin g) → Bool) :
    Network.readExternal (fun _ : FreeBlock R V => g) (freeLane hg room) (fillFree hg room input unused) =
      (fun p _ => input p) := by
  funext p _
  exact fillFree_read hg room input unused p

/-- Grouping the post-sewing argument rows preserves the full tracked tensor with
all of its named unary occurrences and the sum over the physical exterior cables. -/
theorem Bundle.grouped_tensor {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param]
    [CommSemiring E] {b : ℕ} (t : Tracked Team Param Gadget b N) (values : Gadget → E)
    (hosts : FreeBlock R V → N.Site) (aligned : ∀ p, hosts (freeLane hg room p).1 = B.layout.attach p)
    (input : FreePort R r w → Bool) (unused : (Σ _ : FreeBlock R V, Fin g) → Bool) :
    ((((B.tracked t).packExternal (fun _ : FreeBlock R V => g) (freeLane hg room) hosts aligned).valued values).tensor
      (fillFree hg room input unused)) =
    ∑ y : Ports width, (t.valued values).tensor (B.joined (fun p _ => input p) y) := by
  have val := B.layout.value_packExternal (fun _ : FreeBlock R V => g) (freeLane hg room) hosts aligned
    ((B.tracked t).valued values).table (fillFree hg room input unused)
  rw [readExternal_fill hg room] at val
  exact val.trans (B.tracked_tensor t values _)

/-- One public argument descriptor per original team and grid site, irrespective
of the number of literal and pinned bits on that site. -/
theorem freeGroups_port_count (R V : ℕ) : Fintype.card (FreeBlock R V) = (R+1)*V := by simp [FreeBlock]

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewNormalized

/-! # Host retention when sorting the incoming cables before every cut -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Adaptive Packing CellEntries PackedHistoryCircuit.Normalized
open scoped Classical

variable {k D m d d' : ℕ} [NeZero D] {P I K B : Type} [Fintype I] [Fintype B] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d} (e : PaidIdentity K D m)

/-- The input sort, cut, and sewn profile keep every old host and port.
The sorted cable order affects which bits are cut but not the attachment
of an external port. -/
noncomputable def normalizedStage (s : Stage m B d' child) (q : s.Index e) :
    Retains (raw child).layout (s.result e q).pack.layout :=
  (Retains.store (Storage.dense (raw child).layout s.slot)).trans
    (⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => rfl⟩ : Retains s.input.layout (s.result e q).pack.layout)

variable {steps : ℕ} {A : ℕ → Type*} {Bin : Fin steps → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : PackedHistoryCircuit.Normalized.Program (B := Bin) e view) (save : DenseReplay.Saved F)

private noncomputable def savedState (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (q : (F.system.histories n hn a).Index) := (F.system.layer n).state ((F.system.histories n hn a).term q)

/-- Every prior sort and every actual public histogram in the normalized
history contributes its own real vertex address map. -/
noncomputable def normalizedAncestry :
    (n : ℕ) → (hn : n ≤ steps) → (a : Leaves k (A 0) n) →
    (q : (F.system.histories n hn a).Index) →
    Retains (parallelLeaves (fun x => (view 0 x).pack) n a).layout (view n (savedState F n hn a q)).pack.layout
  | 0, _, _, _ => Retains.id _
  | n+1, hn, a, q => by
    let hj := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => savedState F n hj.le (a j) (q.1 j)
    exact (Retains.parallel fun j => normalizedAncestry n hj.le (a j) (q.1 j)).trans
      ((normalizedStage e (F.stage i c) q.2).trans (Retains.store (save i c q.2)))

/-- Flattened original vertex addresses on the actual densely saved
terminal layout of this normalized history. -/
noncomputable def normalizedHosts (a : Fin (k^steps) → A 0)
    (q : (F.system.histories steps le_rfl (leavesEquiv k (A 0) steps a)).Index) :
    Retains (parallelPacks fun i => (view 0 (a i)).pack).layout
      (flattenPack steps (view steps (savedState F steps le_rfl (leavesEquiv k (A 0) steps a) q)).pack).layout :=
  (flatOriginal (fun x => (view 0 x).pack) steps a).trans
    (normalizedAncestry F save steps le_rfl (leavesEquiv k (A 0) steps a) q).flat

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochRoundRecordTree

/-!
# Per-tile public and expanded record bounds on an actual epoch

The same physical histories used for the tensor and site-potential estimate
carry the actual prior and payload records at each vertex. The fixed
subdivision factor, each of the finitely many measured-step factors, and the
final bounded motion give a uniform per-tile bound through the entire tree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

attribute [local instance] portFintype

/-- Retained descriptor histories and extra expanded data associated with each physical box. -/
structure RecordData {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) where
  /-- Number of earlier public descriptor records at this box. -/
  prior : N.Site → ℕ
  /-- Extra expanded data carried by this box. -/
  payload : N.Site → ℕ

/-- Reindexing the input level and the underlying pack transports a site-cap hypothesis
through the exact heterogeneous equality of the original integral route records. -/
theorem RecordData.transfer_site_cap {D d₁ d₂ : ℕ} {P I : Type} [Fintype P] [Fintype I]
    {K : Type*} {bits : P → ℕ} {L : ℝ} {p y : Pack D P bits K} {r₁ : SiteRoutes p I d₁ L}
    {r₂ : SiteRoutes y I d₂ L} (hd : d₁ = d₂) (hp : p = y) (hr : HEq r₁ r₂)
    (data : RecordData y.layout) (ex : Bool) (M : ℕ)
    (hm : ∀ t, localRecords y.layout ex data.prior data.payload (fun v => reduceMove d₂ (r₂.origin v) = t) ≤ M) :
    let stored := cast (congrArg (fun z : Pack D P bits K => RecordData z.layout) hp.symm) data
    ∀ t, localRecords p.layout ex stored.prior stored.payload (fun v => reduceMove d₁ (r₁.origin v) = t) ≤ M := by
  subst d₂; subst y
  obtain rfl := eq_of_heq hr
  exact hm

/-- The per-tile bound on one physical placed pack, including the additive unit. -/
def RecordsWithin {D d : ℕ} {P I : Type} [Fintype P] [Fintype I] {bits : P → ℕ} {R : Type*}
    (p : PlacedPack D P bits R I d) (data : RecordData p.pack.layout) (ex : Bool) (cap : ℕ) : Prop :=
  ∀ t, 1+localRecords p.pack.layout ex data.prior data.payload (fun v => productAddress d (p.site v) = t) ≤ cap

namespace InitialSites

variable {D d : ℕ} {P I : Type} [Fintype I] {R : Type*} [CommSemiring R] {bits : P → ℕ}
  {p : PlacedPack D P bits R I d} {L δ : ℝ} {hδ : 0 < δ}

/-- Subdivision retains the original vertex records and places zero extra records on each new equality box. -/
def installedData (s : InitialSites p L hδ) (data : RecordData s.pack.layout) : RecordData p.pack.layout :=
  cast (congrArg (fun z : PlacedPack D P bits R I d => RecordData z.pack.layout) s.realizes.symm)
    ⟨Sum.elim data.prior (fun _ => 0),Sum.elim data.payload (fun _ => 0)⟩

/-- Every retained input record remains controlled after the actual site subdivision. -/
theorem installedData_within [Fintype P] (s : InitialSites p L hδ) (data : RecordData s.pack.layout) (ex : Bool)
    (M : ℕ) (hM : ∀ t, localRecords s.pack.layout ex data.prior data.payload
      (fun v => reduceMove d (s.routes.origin v) = t) ≤ M) :
    RecordsWithin p (s.installedData data) ex
      ((1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M)) := by
  rcases s with ⟨input,r,rfl⟩
  exact (r.initial_tensor_records (h := δ) data.prior data.payload).2 ex M hM

end InitialSites

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
  {states : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
  {e : PaidIdentity K D m} (F : Program (B := B) e view)

/-- The full record-bound induction, with the actual additive input unit, uniform over every
depth and every physical profile history above the specified original tuple. -/
theorem record_tree {L δ : ℝ} {hδ : 0 < δ} (flat : Fin (k^b) → states 0)
    (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (input : ∀ i, RecordData (sites i).pack.layout)
    (data : ∀ j (z : (F.system.layer j).Name), RecordData (F.executed j z).pack.layout)
    (initial : ∀ i, data 0 (flat i) = (sites i).installedData (input i))
    (ex : Bool) (M : ℕ) (hM : ∀ i t, localRecords (sites i).pack.layout ex (input i).prior (input i).payload
      (fun v => reduceMove (depth 0) ((sites i).routes.origin v) = t) ≤ M)
    (C : Fin b → ℕ)
    (step : ∀ (j : Fin b) (z : (F.system.layer (j.val+1)).Name) (T : ℕ),
      (∀ i, RecordsWithin (F.executed j.val (z.1 i)) (data j.val (z.1 i)) ex T) →
      RecordsWithin (F.executed (j.val+1) z) (data (j.val+1) z) ex (C j*T)) :
    let A := 1+∑ i, C i
    let init := (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M)
    ∀ j ≤ b, ∀ z : (F.system.layer j).Name, F.system.fromInputs (fun a => a ∈ Set.range flat) j z →
      RecordsWithin (F.executed j z) (data j z) ex (A^j*init) := by
  intro A init j
  induction j with
  | zero =>
    intro _ z hz
    obtain ⟨i,rfl⟩ := hz
    rw [initial i,pow_zero,one_mul]
    exact (sites i).installedData_within (input i) ex M (hM i)
  | succ j ih =>
    intro hj z hz t
    let i : Fin b := ⟨j,by omega⟩
    have cap := step i z (A^j*init) (fun u => ih (by omega) (z.1 u) (hz u)) t
    have hci : C i ≤ A := (single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (Nat.le_add_left _ _)
    exact cap.trans ((Nat.mul_le_mul_right (A^j*init) hci).trans_eq (by ring))

omit [NeZero D] [Field K] in
/-- The same physical output, flattened to ordinary row-major free ports, satisfies the
per-tile bound after the final motion. This estimate works for every public or expanded
record field carried by the terminal tree. -/
theorem flat_output_record_bound {l d : ℕ} {L A Cout : ℝ} {H T : ℕ}
    (p : PlacedPack D (Port k P b) (width bits k b) K I l)
    (out : SiteOutput p d L A Cout H) (data : RecordData p.pack.layout) (ex : Bool)
    (hT : 0 < T) (cap : RecordsWithin p data ex T) :
    ∀ t, 1+localRecords (flattenPack b p.pack).layout ex data.prior data.payload
      (fun v => reduceMove d (out.routes.flatten.origin v) = t) ≤ (1+H)*T := by
  intro t
  have hflat := SiteRoutes.flatten_records p.pack ex data.prior data.payload
    (fun v => reduceMove d (out.routes.origin v) = t)
  have hb := out.records_le ex data.prior data.payload T (fun u => (Nat.le_add_left _ _).trans (cap u)) t
  calc
    _ = 1+localRecords p.pack.layout ex data.prior data.payload
        (fun v => reduceMove d (out.routes.origin v) = t) := by
      convert! congrArg (1+·) hflat using 1
    _ ≤ (1+H)*T := (Nat.add_le_add (show 1 ≤ T from hT) hb).trans_eq (by ring)

/-- The fixed factor for the entire site-to-site tree, for either mode of counting. -/
noncomputable def epochRecordFactor (I : Type) [Fintype I] (L δ : ℝ) {b : ℕ} (C : Fin b → ℕ) (H : ℕ) :=
  (1+H)*(1+∑ i, C i)^b*(1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))

/-- A single factor bounds the actual intermediate records and the actual records of every
flattened terminal site pack. It is independent of the original record cap and of the
input leaf tuple. -/
theorem epoch_record_bounds {d : ℕ} {L δ A Cout : ℝ} {H : ℕ} {hδ : 0 < δ} (flat : Fin (k^b) → states 0)
    (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (input : ∀ i, RecordData (sites i).pack.layout)
    (data : ∀ j (z : (F.system.layer j).Name), RecordData (F.executed j z).pack.layout)
    (initial : ∀ i, data 0 (flat i) = (sites i).installedData (input i))
    (ex : Bool) (M : ℕ) (hM : ∀ i t, localRecords (sites i).pack.layout ex (input i).prior (input i).payload
      (fun v => reduceMove (depth 0) ((sites i).routes.origin v) = t) ≤ M)
    (C : Fin b → ℕ)
    (step : ∀ (j : Fin b) (z : (F.system.layer (j.val+1)).Name) (T : ℕ),
      (∀ i, RecordsWithin (F.executed j.val (z.1 i)) (data j.val (z.1 i)) ex T) →
      RecordsWithin (F.executed (j.val+1) z) (data (j.val+1) z) ex (C j*T))
    (out : ∀ i : F.Hist flat, SiteOutput (F.terminal flat i) d L A Cout H) :
    (∀ j ≤ b, ∀ z : (F.system.layer j).Name, F.system.fromInputs (fun a => a ∈ Set.range flat) j z →
      RecordsWithin (F.executed j z) (data j z) ex (epochRecordFactor I L δ C H*(1+M))) ∧
    ∀ i : F.Hist flat,
      let z := (F.system.histories b le_rfl (leavesEquiv k (states 0) b flat)).term i
      let r := data b z
      ∀ t, 1+localRecords (flattenPack b (F.terminal flat i).pack).layout ex r.prior r.payload
        (fun v => reduceMove d ((out i).routes.flatten.origin v) = t) ≤ epochRecordFactor I L δ C H*(1+M) := by
  let S := 1+∑ i, C i
  let init := (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M)
  have hall := record_tree F flat sites input data initial ex M hM C step
  have hS : 0 < S := Nat.add_pos_left (by decide) _
  constructor
  · intro j hj z hz t
    apply (hall j hj z hz t).trans
    calc
      S^j*init ≤ S^b*init := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hS hj)
      _ ≤ (1+H)*(S^b*init) := Nat.le_mul_of_pos_left _ (by omega)
      _ = _ := by unfold epochRecordFactor; dsimp only [S,init]; ring
  · intro i z r t
    have hz := F.system.fromInputs_histories (fun a => a ∈ Set.range flat) b le_rfl
      (leavesEquiv k (states 0) b flat) (allLeaves_of_flat _ b flat (fun j => ⟨j,rfl⟩)) i
    have hb := hall b le_rfl z hz
    have hT : 0 < S^b*init := Nat.mul_pos (pow_pos hS _) (by dsimp [init]; positivity)
    exact (flat_output_record_bound (F.terminal flat i) (out i) r ex hT hb t).trans_eq
      (by unfold epochRecordFactor; dsimp only [S,init]; ring)

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenCompiledSourceTemplate

/-!
# Source-visible stage templates for the native physical allocator

The finite bin system, Hecke word length, compiled candidate ordering and
deviation coefficient are chosen before the input packs or quotient depth.
The motion frames and the quantitative stage calibration use exactly the
same coefficient. A decoded child tuple can use its own labels and actual
wire-selected samples and receive a receipt on that exact stable ordering.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Cover.Frame Hecke Shortening Shortening.Framed Packing
open scoped Classical BorderVNP.Epoch.Cube

universe u

variable {D m : ℕ} [NeZero D] {K : Type u} [Field K]

/-- A native source stage and its quantitative certificates. The compiled
motion coefficient used by the recurrence is the one actually certified
for the frame's returned samples. -/
structure SourceTemplate (e : PaidIdentity K D m) (h H ν : ℝ) (S : Finset (HyperbolicHost (Cube D))) where
  /-- Signed center and direction tolerance of this finite bin system. -/
  tolerance : ℝ
  /-- Actual finite relative bins and canonical lookup charts. -/
  bins : PreparedBins D S h tolerance
  /-- Prepared sample word length. -/
  word : ℕ
  /-- Lowest admissible output level. -/
  floor : ℕ
  /-- The compiled deck trace is defined at positive output depths. -/
  floor_pos : 0 < floor
  /-- Constant controlling the true mean's Euclidean norm. -/
  mean : ℝ
  /-- Nonnegativity required in the quantitative recurrence. -/
  mean_nonneg : 0 ≤ mean
  /-- The exact radius constant supplied by the native sample circuit. -/
  motion : ℕ
  /-- The uniform per-step factor for both types of site record. -/
  record : ℕ
  /-- Quantified physical circuit guarantee for this very word length and radius. -/
  compiled : PreparedBins.CompiledAt.{u} bins word motion
  /-- Install on the actual decoded labels, selected samples and stable row embedding.
  The returned step determines both measured rows and all outgoing site records. -/
  run_selected : ∀ d ≥ floor, ∀ {k rows : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*word)), (∀ i, Catalog.PlacedAt S h (child i)) →
      ∀ (L : PreparedBins.Labels bins (fun i => (child i).pack) (fun i => (child i).active)
        (PreparedBins.childSites child))
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) word)
      (slot : (raw child).layout.Edge ↪ Fin rows), bins.SampleDeviation child L ω hk motion →
      ∃ s : Stage m bins.Bin d child, Nonempty (bins.DenseReceipt e child L ω slot s hk H ν mean motion record)

variable {e : PaidIdentity K D m} {h H ν : ℝ} {S : Finset (HyperbolicHost (Cube D))}

namespace SourceTemplate

variable (src : SourceTemplate e h H ν S)

/-- The public source stage supplies a concrete sorted crossing for each
child tuple and row injection. One may alternatively invoke its
`run_selected` with labels and samples read from a shared upstream frame. -/
theorem realize (d : ℕ) (hd : src.floor ≤ d) {k rows : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*src.word)) (prep : ∀ i, Catalog.PlacedAt S h (child i))
    (slot : (raw child).layout.Edge ↪ Fin rows) :
    ∃ (L : PreparedBins.Labels src.bins (fun i => (child i).pack) (fun i => (child i).active)
      (PreparedBins.childSites child))
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) src.word)
      (s : Stage m src.bins.Bin d child),
        Nonempty (src.bins.DenseReceipt e child L ω slot s hk H ν src.mean src.motion src.record) := by
  obtain ⟨L⟩ := src.bins.exists_childLabels child (fun i => (prep i).sites) (fun i => (prep i).short)
  obtain ⟨ω,hdev⟩ := src.bins.physical_choice src.compiled (src.floor_pos.trans_le hd) hk child L
    (fun i => (prep i).midpoint)
  exact ⟨L,ω,src.run_selected d hd hk child prep L ω slot hdev⟩

/-- Geometric stage view used by the recurrence. Its bin and its successor
catalog are the actual native data of this source template. -/
noncomputable def asTemplate : StageTemplate e (Cube D) h H ν S where
  Bin := src.bins.Bin
  nextSites := src.bins.successorSites src.word e
  word := src.word
  floor := src.floor
  meanFactor := src.mean
  motionFactor := src.motion
  nonneg := ⟨src.mean_nonneg,Nat.cast_nonneg _⟩
  run := by
    intro d hd k hk P bits child prep rows slot
    obtain ⟨L,ω,s,⟨receipt⟩⟩ := src.realize d hd hk child prep slot
    refine ⟨s,?_,?_,⟨receipt.measure⟩,receipt.closure⟩
    · rw [receipt.trace.realizes]; rfl
    · intro c; rw [receipt.trace.realizes]; rfl

end SourceTemplate

/-- All geometric, record and compiled-sample parameters come from the
same prepared finite bin system. -/
theorem sourceTemplate_of_bins (e : PaidIdentity K D m) {η θ : ℝ} (B : PreparedBins D S h η)
    (hm : 0 < m) (hh : 0 ≤ h) (hH : h ≤ H) (ht : 0 ≤ θ) (hθ : θ ≤ ν) (hsafe : θ ≤ 4) (hη : η ≤ θ/4) :
    Nonempty (SourceTemplate e h H ν S) := by
  obtain ⟨n,l,C,u,hu,hl,run⟩ := (B.eventually_dense_receipts e hm hh hH ht hθ hsafe hη).exists
  obtain ⟨N,compiled⟩ := PreparedBins.exists_compiledAt.{u} B n
  exact ⟨{
    tolerance := η
    bins := B
    word := n
    floor := l
    floor_pos := hl
    mean := u
    mean_nonneg := hu
    motion := N
    record := C
    compiled := compiled
    run_selected := fun d hd {_ _} hk {_ _} child prep L ω slot dev =>
      run d hd hk child prep L ω slot N dev }⟩

/-- Source path retaining all true bin, motion frame and record interfaces. -/
abbrev SourcePath (b : ℕ) (e : PaidIdentity K D m) (h H ν : ℝ) :=
  Adaptive.PreparedPath b (SourceTemplate e h H ν) (fun _ src => src.bins.successorSites src.word e)

/-- Projecting the path into its geometric recurrence view retains exactly
the source bins and public samples at each index. -/
noncomputable def SourcePath.asPath {b : ℕ} (path : SourcePath b e h H ν) :
    StagePath b e (Cube D) h H ν :=
  ⟨path.catalog,fun i => (path.pattern i).asTemplate,path.next⟩

/-- A fixed short radius and a source-visible path for every finite round count
and every initial relative catalog, before the fan-in and quotient depth. -/
theorem exists_source_path (e : PaidIdentity K D m) (hm : 0 < m) (hH : 0 < H) (hν : 0 < ν) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1/8 ∧ ∀ b (S : Finset (HyperbolicHost (Cube D))),
      ∃ path : SourcePath b e h H ν, path.catalog 0 = S := by
  let θ := min ν 1
  have ht : 0 < θ := lt_min hν zero_lt_one
  let η := θ/4
  obtain ⟨h₀,hp,charts⟩ := exists_preparedBins (D := D) (show 0 < η from div_pos ht (by norm_num))
  let h := min (min H h₀) (1/8)
  have hh : 0 < h := lt_min (lt_min hH hp) (by norm_num)
  have small : h ≤ min H h₀ := min_le_left ..
  refine ⟨h,hh,min_le_right ..,?_⟩
  intro b S
  apply Adaptive.exists_prepared_path
  intro S'
  obtain ⟨B⟩ := charts h ⟨hh,small.trans (min_le_right ..)⟩ S'
  exact sourceTemplate_of_bins e B hm hh.le (small.trans (min_le_left ..)) ht.le (min_le_left ..)
    ((min_le_right ν 1).trans (by norm_num)) le_rfl

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenDenseSiteCalibration

/-!
# Site potential and exact flat tensor on the publicly sorted histories

Calibrate the number of rounds before selecting their finite catalogs, and
the common fan-in after the catalogs and final motion multiplier are fixed.
The conclusion applies to any specified family of valid final site motions
on these very terminal networks. It can therefore use the motions computed
by the public rounding circuit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Shortening Adaptive Packing Catalog Filter
open scoped Classical Topology
attribute [local instance] portFintype

universe u

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {I : Type} [Fintype I]

/-- The site-to-site quantitative calibration on the dense public program.
Its width coefficient and initial move budget precede the height. Its error,
potential weight and fan-in follow the finite per-stage and final motion
constants. The bound uses the actual leaf maximum on the given input tuple. -/
theorem site_calibration (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν > (0:ℝ), ∃ H > (0:ℝ), ∀ L A : ℝ, 0 ≤ L → 0 ≤ A →
    ∃ b : ℕ, 0 < b ∧ ∀ {δ : ℝ} (hδ : 0 < δ) (B : Fin b → Type) [∀ i, Fintype (B i)]
      (u v : Fin b → ℝ) (Cout : ℝ), (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → 0 ≤ Cout →
    ∃ weight > (0:ℝ), ∃ E > (0:ℝ), ∀ᶠ k : ℕ in atTop, ∃ hk : 0 < k,
    ∀ {P : Type} [Fintype P] {bits : P → ℕ} {states : ℕ → Type u} (depth : ℕ → ℕ)
      (view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j))
      (F : Program (B := B) e view) (V : ℝ), 0 ≤ V →
      (∀ i : Fin b, (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ V) →
      (∀ i c, Nonempty (Stage.Measurements (F.stage i c) hk H ν (u i) (v i))) →
      ∀ (flat : Fin (k^b) → states 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
        {d cap : ℕ} (out : ∀ i : F.Hist flat, SiteOutput (F.terminal flat i) d L A Cout cap),
        (∀ i, (out i).routes.potential weight / (k : ℝ)^b ≤
          maximumLeaf hk id (fun j => (sites j).routes.potential weight)/2 + E*V) ∧
        ∀ x : Ports (fun z : Fin (k^b) × P => bits z.2),
          (parallelPacks (fun i => (sites i).pack)).tensor x =
            ∑ i : F.Hist flat, (flattenPack b (F.terminal flat i).pack).tensor x := by
  obtain ⟨ν,hν,H,hH,cal⟩ := exists_physical_epoch (I := I) e hm
  refine ⟨ν,hν,H,hH,?_⟩
  intro L A hL hA
  obtain ⟨b,hb,coeff⟩ := cal L A hL hA
  refine ⟨b,hb,?_⟩
  intro δ hδ B finite u v Cout hu hv hout
  obtain ⟨weight,hw,E,hE,late⟩ := coeff B u v (Fintype.card (Hop I L δ)) Cout hu hv (Nat.cast_nonneg _) hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [late] with k hk
  obtain ⟨hk,bound⟩ := hk
  refine ⟨hk,?_⟩
  intro P fp bits states depth view F V hV tiles measured flat sites d cap out
  let M := maximumLeaf hk id (fun j => (sites j).routes.potential weight)
  have hM : 0 ≤ M := by
    let i : Fin (k^b) := ⟨0,pow_pos hk _⟩
    obtain ⟨hn,hx⟩ := (sites i).routes.nonneg_width_concentration
    exact (add_nonneg hn (mul_nonneg hw.le hx)).trans (leaf_le_maximum hk id (fun j => (sites j).routes.potential weight) i)
  have initial (i : Fin (k^b)) : (view 0 (flat i)).length ≤ M*L ∧ (view 0 (flat i)).concentration ≤
      M*(Fintype.card (Hop I L δ)/weight) := by
    rw [(sites i).realizes]
    exact ((sites i).routes.initial_placed_bounds hδ hL hw (leaf_le_maximum hk id (fun j => (sites j).routes.potential weight) i)).2
  have est := bound depth view F M V hM hV tiles measured (leavesEquiv k (states 0) b flat)
    (allLeaves_of_flat _ b flat initial)
  refine ⟨?_,fun x => (input_tensor (fun j => view 0 (flat j)) sites x).trans (F.terminal_tensor flat x)⟩
  intro i
  apply le_trans _ (est i)
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold SiteRoutes.potential
  exact (add_le_add (out i).width_le (mul_le_mul_of_nonneg_left (out i).concentration_le hw.le)).trans_eq
    (by rw [mul_assoc]; rfl)

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenDenseSiteInputs

/-!
# Initial site routes and terminal catalogs for publicly sorted epochs

The zero-stage state subdivides the given site route with its original
valued pack. Terminal catalog membership comes from the actually stored
successor, including the dense ordering of its saved cable directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.StagePath

open Crossing Cover Epoch Round Shortening Catalog Packing
open scoped Classical

variable {I : Type} [Fintype I] {D m b : ℕ} [NeZero D] {K : Type*} [Field K]
    {e : PaidIdentity K D m} {h H ν L : ℝ} (path : StagePath b e I h H ν)

/-- Each flat leaf of the sorted program starts at the given input pack and
site routes, with their exact original potential. -/
theorem initial_leaves (hh : 0 < h) :
    ∃ floor : ℕ, ∀ {k : ℕ} {P : Type} {bits : P → ℕ} (w : ℝ) last high,
    path.depth last high 0 = high → floor ≤ high+1 →
    path.catalog 0 = SiteRoutes.startingSites I L h →
    ∀ (input : Fin (k^b) → Pack D P bits K) (routes : ∀ i, SiteRoutes (input i) I high L),
      ∃ flat : Fin (k^b) → path.State P bits k last high 0,
      ∃ initial : ∀ i, InitialSites (flat i).val L hh,
        (∀ i, (initial i).pack = input i) ∧ (∀ i, (initial i).routes.potential w = (routes i).potential w) ∧
        ∀ i, HEq (initial i).routes (routes i) := by
  obtain ⟨floor,init⟩ := SiteRoutes.initial_placedAt (L := L) I hh
  refine ⟨floor,?_⟩
  intro k P bits w last high hstart hfloor hc input routes
  let before := path.depth last high 0
  let r (i) : SiteRoutes (input i) I before L := Adaptive.reindexRoutes hstart.symm (routes i)
  let f (i) : path.State P bits k last high 0 := ⟨(r i).initialPlacedPack hh,by
    rw [hc]
    exact init before (hfloor.trans_eq (congrArg (·+1) hstart.symm)) (r i)⟩
  exact ⟨f,fun i => ⟨input i,r i,rfl⟩,fun _ => rfl,fun i => Adaptive.reindexRoutes_potential _ _ w,
    fun i => Adaptive.reindexRoutes_heq _ _⟩

/-- The same finite segment catalog covers every attained stored terminal
state, uniformly before fan-in, absolute levels, input packs and histograms. -/
theorem terminal_catalog (hh : 2*h ≤ 1/4) :
    ∃ V : Set (SegmentType I), V.Finite ∧
      ∀ {k : ℕ} {P : Type} {bits : P → ℕ} (last high : ℕ)
        (F : path.ProgramAt P bits k last high)
        (flat : Fin (k^b) → path.State P bits k last high 0) (i : F.Hist flat),
        FitsCatalog (F.terminal flat i) V (1/4) := by
  obtain ⟨V,hV,h⟩ := finite_segments (path.catalog b).finite_toSet (2*h)
  refine ⟨V,hV,?_⟩
  intro k P bits last high F flat i
  let z := (F.system.histories b le_rfl (Adaptive.leavesEquiv k (path.State P bits k last high 0) b flat)).term i
  let state := (F.system.layer b).state z
  change FitsCatalog state.val V (1/4)
  intro c
  obtain ⟨act,distinct⟩ := (state.val.active_iff c.val).mp c.property
  have short := state.property.short _ act
  exact ⟨short.trans hh,h _ _ _ (state.property.sites _) (state.property.sites _) distinct short⟩

end PackedHistoryCircuit.Normalized.StagePath

end BorderVNP
end Computability
end OAI

end
