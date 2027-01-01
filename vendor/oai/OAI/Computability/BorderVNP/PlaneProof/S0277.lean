module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0025
public import OAI.Computability.BorderVNP.PlaneProof.S0266
public import OAI.Computability.BorderVNP.PlaneProof.S0204
public import OAI.Computability.BorderVNP.PlaneProof.S0240
public import OAI.Computability.BorderVNP.PlaneProof.S0247
public import OAI.Computability.BorderVNP.PlaneProof.S0255
public import OAI.Computability.BorderVNP.PlaneProof.S0267
public import OAI.Computability.BorderVNP.PlaneProof.S0268
public import OAI.Computability.BorderVNP.PlaneProof.S0257

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalScheduleGeometry

/-! # Geometry, packet stream and tail estimates on the same processor range -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales TeamContraction TeamContraction.ProcessorSlots VPVNP.BurstRAM
open GeometryAdviceRate (packetWords)

variable {pc m g : ℕ} {Q Γ : Type} [Fintype Q]

/-- Physical geometry and stream for the 64-register, 32-argument evaluator. -/
def jointGeometryAt (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
    (E d copies : ℕ) (α τ A B : ℝ) (n r : ℕ) : Prop :=
  ∀ V dB original gates u o b dense : ℕ, ∀ L : Packing.Directory.Layout,
    1 ≤ b → gates ≤ 4*original →
    ((original+u+o*b:ℕ):ℝ) ≤ A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^d →
    ((V*dB:ℕ):ℝ) ≤ B*volume τ r n*(logWidth r n:ℝ)^d →
    (dB:ℝ) ≤ B*(logWidth r n:ℝ)^d → L.literal = literal α n →
    let W := logWidth r n^(E+1)
    let R := teams α τ copies n
    let start := freeStart P lib r W n
    let words := packetWords gates u o b
    let bits := words*W
    let stripe := geometryStripe L.literal bits r dense words
    SiteGeometry P lib α (τ/5) r n (R-1) W (Wires.sortExponent (block (τ/5) n)) ∧
      JointRoom L start (siteFree P lib α r W n) (emptyBoot start) stripe ∧
      bits ≤ r*stripe.width ∧ GeometryAdviceRate.ticks gates u o b W + bits ≤ r*width n (95/100:ℝ) ∧
      dB ≤ L.literal/2 ∧ copies^epochs τ n*V*dB ≤ R*r*(L.literal/2)

/-- Uniformity in fixed program and library, with both chosen ahead of the input length. -/
def GeometryBudget (E d copies : ℕ) (α τ ω : ℝ) : Prop :=
  ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
    ∀ {pc m g : ℕ} {Q Γ : Type} [Fintype Q]
      (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Q Γ m g),
      AdmissibleRange ω (jointGeometryAt P lib E d copies α τ A B)

theorem GeometryBudget.shrink {E d copies : ℕ} {α τ u v : ℝ}
    (b : GeometryBudget E d copies α τ v) (huv : u ≤ v) :
    GeometryBudget E d copies α τ u :=
  fun A B ha hb _ _ _ _ _ _ P lib => (b A B ha hb P lib).shrink huv

theorem exists_geometryBudget {α τ : ℝ} (ha : 0 < α) (has : α < 1/1000)
    (ht : 0 < τ) (hts : τ < α/100) (E d copies : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ GeometryBudget E d copies α τ ω := by
  obtain ⟨ω,hω,fit⟩ := eventually_joint_geometry E d ha has ht hts
    (show 0 < τ/5 by positivity) (show τ/5 ≤ α by linarith)
  refine ⟨ω,hω,?_⟩
  intro A B hA hB pc m g Q Γ fq P lib
  filter_upwards [fit A B hA hB P lib] with n hn
  intro r hr room V dB original gates u o b dense L
  exact hn r (teams α τ copies n-1) copies V dB original gates u o b dense L hr room

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalBottomSubstitution

/-! # Named, physically grouped bottom bundles of the substituted row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal.CellEntries Cover TeamContraction ParseBatch ParseBatchVerifier
open Prewire Diagonal.ExternalSew.GridHosts VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {R r pins link n D q depth t inner g : ℕ} {Edge Gadget : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {state : Fin g}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The true private assignments and local tables of the named fine
verifier installed in the public zero-literal directory. -/
noncomputable def seed (z : W.Hidden position) : Tracked Unit
    (GrammarLabel (Fin n × Bool) (Fin g) n) Gadget (Nat.clog 2 (r*(2*d.val+1)+1))
    (wiredGrid G q depth order position) :=
  Tracked.castLayout (W.seedGrid_eq position) ⟨W.seedTags position z,W.seedWords position z⟩

/-- The field-polynomial value of these transported public tables. -/
theorem seed_read {E : Type*} [CommRing E] (values : Gadget → E)
    (x : Fin r × Fin (publicWidth G) → Bool) :
    (∑ z : W.Hidden position, ((W.seed position z).valued values).tensor (fun p _ => x p)) =
      MvPolynomial.map (Int.castRingHom E) (∑ int : Edge → Bool,
        ∏ j, labelQuery d state (fun l => readInput (Function.uncurry (source G)) x int (j,l))) := by
  refine (Finset.sum_congr (Finset.ext fun _ => by simp) fun z _ => ?_).trans (W.seed_value position values x)
  exact Tracked.castLayout_tensor (W.seedGrid_eq position) ⟨W.seedTags position z,W.seedWords position z⟩ values _

/-- The actual table in a repeated, grouped public tile. The named original
seed, route and private choices are kept as data. -/
noncomputable def bundle (copies : ℕ) (z : Fin copies → W.Hidden position) :
    Tracked (Fin copies × Unit) (GrammarLabel (Fin n × Bool) (Fin g) n) Gadget
      (Nat.clog 2 (r*(2*d.val+1)+1))
      ((wiredGrid G q depth order position).groupedRepeat
        (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) => blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2))))
        order copies) :=
  Tracked.groupedCopies _ (wiredLane G _ Fintype.card_pos) order (wired_aligned G q depth order position)
    (W.seed position) z

/-- The fields of all original processors, read back from the actual grouped
addresses. Private fine assignments vary independently across copies. -/
theorem bundle_read {E : Type*} [CommRing E] (values : Gadget → E) (copies : ℕ)
    (x : Ports (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) =>
      copies*blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2)))))
    (fields : Fin copies → Fin r × Fin (publicWidth G) → Bool)
    (reads : ∀ i p, let a := Network.repeatLane (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) =>
      blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2)))) (wiredLane G _ Fintype.card_pos) copies (i,p)
      x a.1 a.2 = fields i p) :
    (∑ z : Fin copies → W.Hidden position, ((W.bundle position copies z).valued values).tensor x) =
      ∏ i, MvPolynomial.map (Int.castRingHom E) (∑ int : Edge → Bool,
        ∏ j, labelQuery d state (fun l => readInput (Function.uncurry (source G)) (fields i) int (j,l))) := by
  refine (Tracked.sum_groupedCopies _ (wiredLane G _ Fintype.card_pos) order
    (wired_aligned G q depth order position) (W.seed position) values x).trans ?_
  apply Finset.prod_congr rfl
  intro i _
  refine Eq.trans ?_ (W.seed_read position values (fields i))
  apply Finset.sum_congr rfl
  intro z _
  apply congrArg ((W.seed position z).valued values).tensor
  funext p _
  exact reads i p

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSiteExecution

/-! # Actual site-to-site epochs acting on conditioned parameter polynomials -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing Catalog
open scoped Classical BigOperators BorderVNP.Epoch.Cube

private def sameStorage {D : ℕ} {P : Type*} {bits : P → ℕ} {N M : Network D P bits}
    (eqn : N = M) : Storage N M := eqn ▸ Storage.id N

variable {D m rounds k : ℕ} [NeZero D] {E Team Param Gadget P : Type} [Field E]
    [Fintype Team] [Fintype Param] [Fintype P] {exp : ℕ} {bits : P → ℕ} {e : PaidIdentity E D m}
    {h H ν : ℝ} {path : StagePath rounds e (Cube D) h H ν} {C : Fin rounds → ℕ}
    {last high : ℕ} {hk : 0 < k} {machine : SiteMachine path C last high hk P bits}
    {low : ℕ} {L weight error A Cout : ℝ} {cap : ℕ} {hh : 0 < h}
    {input : Fin (k^rounds) → Pack D P bits E} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
    (run : SiteExecution (low := low) machine hh input route weight error A Cout cap)

namespace SiteReplay

/-- The leaf tags travel from the actual input pack, through its precise
subdivision, onto the prepared state selected by this site execution. -/
noncomputable def installed (i : Fin (k^rounds)) (t : Tracked Team Param Gadget exp (input i).layout) :
    Tracked Team Param Gadget exp (run.flat i).val.pack.layout := by
  let data := run.initialSites i
  let original := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let stored := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact stored.tracked ((original.tracked t).subdivide (data.routes.routes h))

/-- The genuine equality factors add one assignment per carried wire word. -/
theorem installed_tensor {R : Type*} [CommSemiring R] (i : Fin (k^rounds)) (t : Tracked Team Param Gadget exp (input i).layout)
    (values : Gadget → R) (x : Ports bits) :
    ((installed run i t).valued values).tensor x = (t.valued values).tensor x := by
  let data := run.initialSites i
  let original := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let stored := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact (stored.tracked_tensor _ values x).trans
    (((original.tracked t).subdivide_tensor (data.routes.routes h) values x).trans
      (original.tracked_tensor t values x))

/-- Direct storage in the site machine leaves all wire labels intact. -/
noncomputable def storage (machine : SiteMachine path C last high hk P bits) : ProgramStorage machine.F :=
  ProgramStorage.ofLayoutEq machine.F fun i c q =>
    congrArg (fun p => p.pack.layout) (machine.stored i c q).symm

variable (pos : e.Entry → Gadget) (t : ∀ i, Tracked Team Param Gadget exp (input i).layout)

/-- The actual flat output and its unary readback at the profile chosen by
the geometric execution's own enumeration. -/
noncomputable def term (j : Fin run.expansion.terms) :
    Tracked (Fin (k^rounds) × Team) Param Gadget exp (run.expansion.pack j).layout :=
  Replay.terminal machine.F (storage machine) pos run.flat
    (fun i => installed run i (t i)) (run.enum j)

/-- Every attained site epoch, including its equality subdivisions and
final rounding, acts on arbitrary conditioned source entries and preserves
their polynomial sum on the exact same physical networks as (6.1). -/
theorem sum_terms (values : Gadget → E) (lookup : ∀ i, values (pos i) = e.entry i)
    (x : Ports (fun p : Fin (k^rounds) × P => bits p.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ j, ((term run pos t j).valued values).tensor x := by
  let leaf := fun i => installed run i (t i)
  refine Eq.trans (Finset.prod_congr rfl fun i _ => (installed_tensor run i (t i) values (fun p => x (i,p))).symm) ?_
  refine (Replay.terminal_sum machine.F (storage machine) pos values lookup run.flat leaf x).trans ?_
  exact (run.enum.sum_comp (fun q => ((Replay.terminal machine.F (storage machine) pos run.flat leaf q).valued values).tensor x)).symm

end SiteReplay
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalGridBlockHosts

/-! # Sewing the exterior fields at the retained hosts of the real bottom grids

The original host is determined by the team group and the block ordinal in
the public deck order. A shortening history's retained-site map gives the
final attachment of every port, even when several teams share a bottom box.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Cover Crossing Packing Packing.DeckGrid TeamContraction ParseBatch CellEntries
open scoped Classical BigOperators

variable {R r t pins link inner n D : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (q depth : ℕ) (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (groups copies : ℕ) (h : groups*copies = R+1)

/-- Number of original tiles in a bottom deck grid. -/
noncomputable abbrev tileCount (q depth : ℕ) := Fintype.card (Fin q → Deck (depth+2))

/-- Original integral processor block width for a bottom grid. -/
noncomputable abbrev inputBlockWidth (r n q depth : ℕ) := blockWidth (r*n) (tileCount q depth)

/-- The actual parallel array of repeated bottom wired grids with one
copy-sliced word per physical tile. -/
noncomputable abbrev groupedBottom :=
  Network.parallel fun _ : Fin groups =>
    (wiredGrid G q depth order position).groupedRepeat
      (fun _ : Fin (tileCount q depth) => inputBlockWidth r n q depth) order copies

variable (L : Network D (Fin groups × Fin (tileCount q depth)) (fun _ => copies * inputBlockWidth r n q depth))
    (retain : Retains (groupedBottom G q depth order position groups copies) L)

/-- The exterior blocks of a compressed grouped pack are hosted at the images
of their actual bottom grid tiles under the history's retained-site map. -/
noncomputable def blockHosts
    (retain : Retains (groupedBottom G q depth order position groups copies) L) :
    BlockHosts (R := R) (r := r) (w := G.program.length+t) (link := link)
      (FineView.layout L (groupedLane G (tileCount q depth) Fintype.card_pos groups copies h))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (inputBlockWidth r n q depth) := by
  refine ⟨fun z => retain.site ⟨(teamBlocks groups copies h z.1).1,
    baseHost (S := Fin q → Deck (depth+2)) order z.2⟩,?_⟩
  intro p
  change L.attach (groupedLane G (tileCount q depth) Fintype.card_pos groups copies h p).1 = _
  rw [retain.attach]
  have hp : rawBlock (w := G.program.length+t) (link := link) (inputBlockWidth r n q depth) p =
      (p.1,(teamOrdinal p).val / inputBlockWidth r n q depth) := by
    rw [teamOrdinal_val]
    rfl
  rw [hp]
  exact congrArg retain.site (grouped_attach G q depth order position groups copies h p)

/-- Sewing the real exterior intervals of the retained network contracts
each global exterior assignment once in the grouped polynomial tensor. -/
theorem compressed_tensor {Team Param Gadget K : Type*} [Fintype Team] [Fintype Param]
    [CommSemiring K] {b : ℕ} (t0 : Tracked Team Param Gadget b L) (values : Gadget → K)
    (pin : Fin pins → Bool) :
    let lane := groupedLane G (tileCount q depth) Fintype.card_pos groups copies h
    let hosts := blockHosts G q depth order position groups copies h L retain
    ((hosts.bundle.tracked (FineView.tracked L lane t0)).valued values).tensor
      (fun p _ => freeBits G pin p) =
      ∑ ext : Exterior R r link → Bool, (t0.valued values).tensor
        (FineView.extend lane (fun p _ => Prewire.publicBits G p.1 pin ext p.2)) := by
  dsimp only
  exact physical_tracked G (blockHosts G q depth order position groups copies h L retain)
    (FineView.tracked L _ t0) values pin

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFreePhysical

/-! # Contraction at the actual grouped literal and pinned processor slots -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing CellEntries TeamContraction ParseBatch
open scoped Classical BigOperators

variable {R r w link V g D : ℕ} {P : Type} {N : Network D P (fun _ => 1)}
    {physical : PublicPort R r w link ≃ P} (h : BlockHosts N physical g)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)

/-- Select the actual stored host of a named original grid block. -/
def BlockHosts.groupOwner (a : FreeBlock R V) : N.Site := h.host (a.1,a.2.val)

/-- The sewn network and the free slot packing use the same retained original
grid-block host at every literal and pin bit. -/
theorem BlockHosts.groupAligned (p : FreePort R r w) :
    h.groupOwner (freeLane hg room p).1 = h.bundle.layout.attach p := by
  let u := publicPortEquiv R r w link (.inl p)
  change h.host (u.1,(teamOrdinal u).val/g) = N.attach (physical u)
  rw [h.attach,teamOrdinal_val]
  rfl

/-- The fully sewn and grouped network retains every tracked use bit and tag. -/
noncomputable def BlockHosts.grouped {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
    {b : ℕ} (t : Tracked Team Param Gadget b N) :=
  (h.bundle.tracked t).packExternal (fun _ : FreeBlock R V => g) (freeLane hg room) h.groupOwner (h.groupAligned hg room)

variable {t d inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    {physical : PublicPort R r (G.program.length+t) link ≃ P} (h : BlockHosts N physical g)
    (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)

/-- Whatever bits the receiver stores in exterior gaps or padding, the contraction
reads exactly its actual free-field deliveries and sums over all real exterior wire
assignments. No branch depends on the contents of an unused lane. -/
theorem physical_grouped {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param] [CommSemiring E]
    {b : ℕ} (t0 : Tracked Team Param Gadget b N) (values : Gadget → E) (pin : Fin d → Bool)
    (bank : Ports (fun _ : FreeBlock R V => g))
    (delivered : ∀ p, bank (freeLane hg room p).1 (freeLane hg room p).2 = freeBits G pin p) :
    ((h.grouped hg room t0).valued values).tensor bank =
      ∑ ext : Exterior R r link → Bool, (t0.valued values).tensor
        (fun p _ => Prewire.publicBits G (physical.symm p).1 pin ext (physical.symm p).2) := by
  have eq : Network.readExternal _ (freeLane hg room) bank = fun p _ => freeBits G pin p :=
    funext fun p => funext fun _ => delivered p
  have val := h.bundle.layout.value_packExternal (fun _ : FreeBlock R V => g) (freeLane hg room)
    h.groupOwner (h.groupAligned hg room) ((h.bundle.tracked t0).valued values).table bank
  rw [eq] at val
  exact val.trans (physical_tracked G h t0 values pin)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenExecutedEpoch

/-!
# Uniform parameters and actual histories of the site-to-site epoch

One prepared schedule includes the number of rounds, the fan-in, all
relative site catalogs, the word cutoffs and the local record factors.
After fixing a deep level and an external port list, one selected program
serves all inputs. The numeric and tensor conclusions also hold for any
other program on that same schedule carrying the specified measurements,
record bounds and literal storage equalities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Cover Epoch Epoch.Round Adaptive Packing Catalog Filter
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The finite geometric and quantitative constants of one whole epoch. -/
structure SiteSchedule where
  /-- Public site move budget. -/
  budget : ℝ
  positiveBudget : 0 < budget
  /-- This budget includes the fixed routing generators in each factor. -/
  generators : ∀ s : Cube D → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) →
    s ∈ allowedMoves (Cube D) budget
  /-- Geodesic subdivision scale used throughout the epoch. -/
  radius : ℝ
  positiveRadius : 0 < radius
  smallRadius : radius ≤ 1/8
  /-- The chosen scale and tolerance in the crossing saving. -/
  savingScale : ℝ
  /-- Relative endpoint tolerance in the prepared charts. -/
  tolerance : ℝ
  /-- Number of K-way rounds and the common fan-in. -/
  rounds : ℕ
  positiveRounds : 0 < rounds
  /-- Number of child packs combined at each internal node. -/
  fanIn : ℕ
  atLeastTwo : 2 ≤ fanIn
  /-- The actual prepared relative catalog and motion table in each round. -/
  path : StagePath rounds e (Cube D) radius savingScale tolerance
  /-- Uniform per-child descriptor and expanded-load multipliers. -/
  factors : Fin rounds → ℕ
  /-- Word length reserved for final site rounding. -/
  last : ℕ
  /-- Final local record multiplier under that site motion. -/
  finalCap : ℕ
  /-- Multipliers for the final width and incidence concentration. -/
  finalWidth : ℝ
  /-- Factor for the final rounded incidence norm. -/
  finalConcentration : ℝ
  /-- Lower bound on the level at which the epoch may return its output. -/
  floor : ℕ
  /-- Potential weight and additive error per input tile. -/
  weight : ℝ
  positiveWeight : 0 < weight
  /-- Additive coefficient multiplying the number of input tiles. -/
  error : ℝ
  positiveError : 0 < error

namespace SiteSchedule

variable {e} (S : SiteSchedule e)

/-- A positive input count in each combining round. -/
theorem positiveFanIn : 0 < S.fanIn := Nat.lt_of_lt_of_le (by decide) S.atLeastTwo

/-- Total number of congruence levels used by this epoch. -/
def drop : ℕ := Levels.totalDrop (fun i => (S.path.pattern i).word) S.last

/-- The higher input level, given the lower output offset. -/
def inputLevel (d : ℕ) := d+1+S.drop

/-- The program type, fixed before specifying an actual input tuple. -/
abbrev Machine (d : ℕ) (P : Type) (bits : P → ℕ) :=
  SiteMachine S.path S.factors S.last (S.inputLevel d) S.positiveFanIn P bits

/-- The execution for the actual input tuple and this program, with its original and final site moves. -/
abbrev Execution {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (M : S.Machine d P bits)
    (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.inputLevel d) S.budget) :=
  SiteExecution (low := d+1) M S.positiveRadius input route S.weight S.error
    S.finalWidth S.finalConcentration S.finalCap

end SiteSchedule

/-- Uniform existence of the actual site programs and complete executions.
The arbitrary-program clause lets public reconstruction use its particular
admissible chosen motions and record-bearing program on this schedule. -/
theorem exists_site_executions (hm : 0 < m) :
    ∃ S : SiteSchedule e, ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ),
      Nonempty (S.Machine d P bits) ∧ ∀ (M : S.Machine d P bits)
      (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
      (route : ∀ i, SiteRoutes (input i) (Cube D) (S.inputLevel d) S.budget),
        Nonempty (S.Execution M input route) := by
  let I := Cube D
  obtain ⟨L,hL,hgen,ν,hν,H,hH,b,hb,close⟩ := actual_site_epoch (I := I) e hm
  obtain ⟨h,hh,hshort,prepare⟩ := exists_record_path e hm hH hν
  let initial := SiteRoutes.startingSites I L h
  obtain ⟨path,hpath,C,hC⟩ := prepare b initial
  obtain ⟨V,hV,fits⟩ := path.terminal_catalog (by linarith)
  obtain ⟨a,R,A,Cout,calibrate⟩ := close hh V hV
  obtain ⟨weight,hw,E,hE,k0⟩ := calibrate (fun i => (path.pattern i).Bin)
    (fun i => (path.pattern i).meanFactor) (fun i => (path.pattern i).motionFactor)
    (fun i => (path.pattern i).nonneg.1) (fun i => (path.pattern i).nonneg.2)
  obtain ⟨k,⟨hk,round⟩,hk2⟩ := (k0.and (eventually_ge_atTop 2)).exists
  obtain ⟨startFloor,leaves⟩ := path.initial_leaves (L := L) hh
  let word := fun i => (path.pattern i).word
  let drop := Levels.totalDrop word a
  let floor := max startFloor (∑ i, (path.pattern i).floor)
  let S : SiteSchedule e := ⟨L,hL,hgen,h,hh,hshort,H,ν,b,hb,k,hk2,path,C,a,R,A,Cout,floor,weight,hw,E,hE⟩
  refine ⟨S,?_⟩
  intro d hd P inst bits
  let high := d+1+drop
  have hhigh : path.threshold a 1 ≤ high := by
    change drop + (1 + ∑ i, (path.pattern i).floor) ≤ d+1+drop
    have hf : (∑ i, (path.pattern i).floor) ≤ d := (le_max_right ..).trans hd
    omega
  obtain ⟨F,measured,records,stored⟩ :=
    path.program_at_start_records (P := P) (bits := bits) C hC a 1 high hhigh hk
  refine ⟨⟨⟨F,measured,records,stored⟩⟩,?_⟩
  intro M input route
  obtain ⟨hs,_,hfloor⟩ := Levels.of_start word a 1 (fun i => (path.pattern i).floor) hhigh
  obtain ⟨flat,initialSites,orig,oldCost,oldRoutes⟩ := leaves (k := k) (bits := bits) weight a high hs
    (by dsimp [high]; have := (le_max_left startFloor _).trans hd; omega) hpath input route
  have hfinal : path.depths a high b + 1 = d+2+2*a := by
    change Levels.level word (high-drop) a b + 1 = _
    rw [Levels.finish]; dsimp [high]; omega
  let depth := path.depths a high
  let view := fun n (p : path.State P bits k a high n) => p.val
  have vol (i : Fin b) : (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ Fintype.card (I → Deck (high+1)) := by
    have hn := Levels.tiles_le_start word I (high-drop) a (i.val+1)
    rw [hs] at hn
    exact_mod_cast hn
  obtain ⟨out,pot,expand⟩ := round depth view M.F (Fintype.card (I → Deck (high+1))) (Nat.cast_nonneg _)
    vol M.measured d hfinal flat initialSites (fits a high M.F M.stored flat)
  refine ⟨{
    flat := flat
    initialSites := initialSites
    originalPack := orig
    originalRoutes := oldRoutes
    out := out
    bound := ?_
    tensor := ?_
  }⟩
  · intro i
    have he := pot i
    rw [funext oldCost] at he
    exact he
  · intro x
    have he := expand x
    rw [funext orig] at he
    exact he

end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchWiredWitnessTape

/-! # A named routed witness chosen before the private tape literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {D q depth R r pins link k a regs w e width : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(cutWidth (k+1)+a))+R*link+
      Wires.innerWidth r regs w e width ≤ k+1)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))

/-- The shared zero-literal layout on the actual tape sorter and register-frame wires. -/
abbrev tapeTemplate (pins : ℕ) :=
  tapeWiring p (fun _ _ (_ : Fin a) => false)
    (Wires.ownerSlots (r := r) (k := regs) (w := w) (e := e) (W := width)) pins link (k+1) fit

/-- The real degree-component table and its designated root slot on the
fixed zero-tail tape wiring. A witness can be selected before any literal installation. -/
theorem exists_tapeWitness (s : ℕ) (hr : ((k+1)+s+2)^24 ≤ r) :
    Nonempty (WiredWitness (tapeTemplate p fit pins) (Fin.last k) D q depth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s)) := by
  have hr₀ : 0 < r := (Nat.pow_pos (by omega : 0 < (k+1)+s+2)).trans_le hr
  exact exists_wiredWitness _ _ _ _ _ _ _ s rfl (by simp [Nat.mul_comm]) hr
    (tape_edges_le r regs w e width hr₀)

namespace WiredWitness

variable {s : ℕ} {order}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D q depth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- After the private literal tail is installed, the *original named* zero-template
witness has the desired physical team contraction. Its site names, private routes,
hidden assignments and tagged local table functions are retained. -/
theorem tape_seed_value {Gadget : Type} {E : Type*} [CommRing E] (values : Gadget → E)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (team : Fin (R+1))
    (pin : Fin pins → Bool) (ext : Exterior R r link → Bool) :
    let G := tapeWiring p free (Wires.ownerSlots (r := r) (k := regs) (w := w) (e := e) (W := width)) pins link (k+1) fit
    (∑ z : W.Hidden position, (W.seedGrid position).value
      (fun v b x => interpret values (W.seedTags position z v b x)) (fun j _ => publicBits G team pin ext j)) =
    MvPolynomial.map (Int.castRingHom E) (∑ int : Wires.Edge r regs w e width → Bool,
      ∏ j, labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s) (G.word pin ext int team j)) := by
  intro G
  refine (W.seed_value position values (publicBits G team pin ext)).trans ?_
  apply congrArg (MvPolynomial.map (Int.castRingHom E))
  refine (wired_queries_actual G (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s) team pin ext).trans ?_
  exact Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl

end WiredWitness
end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochRoundTrackedRecords

/-!
# Installing actual records at every chosen histogram

Carry each box's inherited descriptor history and extra payload as part of
the physical state. Distinct occurrences of the same starting tensor may
carry different input records. The choice of physical step ignores these
extra fields and keeps the same measurement and record factor. Its successor
uses exactly the sewn record maps of that selected histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Shortening BorderVNP.Shortening.Adaptive BorderVNP.Cover BorderVNP.Crossing Finset
open scoped Classical

attribute [local instance] portFintype

variable {I P : Type} [Fintype I] {D d : ℕ} {K : Type*} {bits : P → ℕ}

/-- Transfer record fields when the physical pack is stored with an equal representation. -/
def transferData {p y : PlacedPack D P bits K I d} (h : p = y) (data : RecordData p.pack.layout) :
    RecordData y.pack.layout := h ▸ data

/-- A relabelling by pack equality preserves every record-cap test. -/
theorem recordsWithin_transfer [Fintype P] {p y : PlacedPack D P bits K I d} (h : p = y)
    (data : RecordData p.pack.layout) (ex : Bool) (T : ℕ) :
    RecordsWithin y (transferData h data) ex T ↔ RecordsWithin p data ex T := by cases h; rfl

end Epoch.Round

namespace Shortening.Adaptive.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
  {states : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
  {e : PaidIdentity K D m} (F : Program (B := B) e view)

/-- Literal storage of the computed physical result by the stage path. -/
def Direct : Prop := ∀ i c q, view (i.val+1) (F.advance i c q) = (F.step i c).result e q

/-- Refine each physical state by its actual retained public and expanded fields. -/
abbrev Tracked (view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j))
    (j : ℕ) := Σ a : states j, RecordData (view j a).pack.layout

/-- The geometric view of a record-carrying state. -/
def trackedView (view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j))
    (j : ℕ) (z : Tracked view j) := view j z.1

/-- For each chosen histogram, the new records are exactly the sewn prior and payload maps. -/
noncomputable def sewData (i : Fin b) (c : Fin k → Tracked view i.val) (q : (F.step i (fun j => (c j).1)).Index e) :
    RecordData ((F.step i (fun j => (c j).1)).result e q).pack.layout where
  prior := (F.step i (fun j => (c j).1)).resultPrior e q (fun j => (c j).2.prior)
  payload := (F.step i (fun j => (c j).1)).resultPayload e q (fun j => (c j).2.payload)

set_option maxHeartbeats 2000000 in
/-- The program that executes the very same measured steps and installs their sewn records. -/
noncomputable def withRecords (direct : F.Direct) : Program (B := B) e (trackedView view) where
  step i c := F.step i (fun j => (c j).1)
  advance i c q := ⟨F.advance i (fun j => (c j).1) q,
    transferData (direct i (fun j => (c j).1) q).symm (F.sewData i c q)⟩
  tensor i c q x := F.tensor i (fun j => (c j).1) q x
  length i c q := F.length i (fun j => (c j).1) q
  concentration i c q := F.concentration i (fun j => (c j).1) q

omit [Fintype P] in
/-- The additional data have no effect on the stored physical layout or local tensor. -/
theorem withRecords_direct (direct : F.Direct) : (F.withRecords direct).Direct :=
  fun i c q => direct i (fun j => (c j).1) q

/-- The actual record fields on the executed network at each reached history. -/
noncomputable def historyRecords (direct : F.Direct) (j : ℕ) (z : ((F.withRecords direct).system.layer j).Name) :
    RecordData ((F.withRecords direct).executed j z).pack.layout :=
  transferData ((F.withRecords direct).executed_eq_state (F.withRecords_direct direct) j z).symm
    (((F.withRecords direct).system.layer j).state z).2

set_option maxHeartbeats 2000000 in
/-- Each certified physical step gives the exact induction step on the installed records.
This applies to every initial record assignment and to both counting modes. -/
theorem historyRecords_step (direct : F.Direct) (hk : 0 < k) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.step i c).RecordFactor e (C i)) (ex : Bool) (i : Fin b)
    (z : ((F.withRecords direct).system.layer (i.val+1)).Name) (T : ℕ)
    (hT : ∀ j, RecordsWithin ((F.withRecords direct).executed i.val (z.1 j))
      (F.historyRecords direct i.val (z.1 j)) ex T) :
    RecordsWithin ((F.withRecords direct).executed (i.val+1) z)
      (F.historyRecords direct (i.val+1) z) ex (C i*k*T) := by
  let G := F.withRecords direct
  let c (j : Fin k) := (G.system.layer i.val).state (z.1 j)
  let q : (F.step i (fun j => (c j).1)).Index e := z.2.2
  have hchild (j : Fin k) : RecordsWithin (view i.val (c j).1) (c j).2 ex T :=
    (recordsWithin_transfer _ _ _ _).mp (hT j)
  have hpos : 0 < T := (Nat.add_pos_left (by decide : 0 < 1) _).trans_le (hchild ⟨0,hk⟩ 1)
  have cap := cert i (fun j => (c j).1) q ex (fun j => (c j).2.prior) (fun j => (c j).2.payload) (T-1)
    (fun j t => by
      have ht := hchild j t
      have he : localRecords (view i.val (c j).1).pack.layout ex (c j).2.prior (c j).2.payload
          (fun v => productAddress (depth i.val) ((view i.val (c j).1).site v) = t) ≤ T-1 := by omega
      convert! he using 1)
  rw [show 1+(T-1) = T by omega] at cap
  apply (recordsWithin_transfer _ _ _ _).mpr
  change RecordsWithin (view (i.val+1) (F.advance i (fun j => (c j).1) q))
    (transferData (direct i (fun j => (c j).1) q).symm (F.sewData i c q)) ex _
  apply (recordsWithin_transfer _ _ _ _).mpr
  intro t
  have ht := cap t
  unfold PlacedStep.resultLocalRecords at ht
  dsimp only [sewData]
  let output := (F.step i (fun j => (c j).1)).result e q
  let counts (f : Fintype (Fin k × Port k P i.val)) := 1+@localRecords D _ f _ output.pack.layout ex
    (F.sewData i c q).prior (F.sewData i c q).payload (fun v => productTileName _ (output.site v) = t)
  have same := congrArg counts (Subsingleton.elim (portFintype (k := k) (P := P) (b := i.val+1))
    (instFintypeProd (Fin k) (Port k P i.val)))
  exact same.le.trans ht

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenSourceSelectedPath

/-!
# Installing the compiled choices of a whole source path

A selected stage records its actual decoded labels and frame-selected
samples. Choosing such data at every child tuple yields one program whose
input cable order, receipt, site record factor and stored histogram rows all
refer to those selections. The equality of scheduled depths is explicit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Cover.Frame Hecke Shortening Shortening.Framed Packing
open scoped Classical BorderVNP.Epoch.Cube

variable {D m b k d old : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ}

namespace SourceTemplate

variable (src : SourceTemplate e h H ν S)

/-- Publicly decoded endpoint labels and the selected sample for every
child, with the deviation certificate supplied by the sample frame. -/
structure Selection (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*src.word)) (hk : 0 < k) where
  /-- The common label bank determined from the actual old endpoints. -/
  labels : PreparedBins.Labels src.bins (fun i => (child i).pack) (fun i => (child i).active)
    (PreparedBins.childSites child)
  /-- Frame-selected word, factor permutation and posttranslation of each child. -/
  sample : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) src.word
  /-- The true finite sample law gives this deviation for those exact labels. -/
  bound : src.bins.SampleDeviation child labels sample hk src.motion

/-- The very same public selection at an arithmetically equal scheduled
input level. Eliminating the level equality recovers the literal labels
and samples without any address permutation. -/
def SelectionAt (he : old = d+2*src.word) (child : Fin k → PlacedPack D P bits K (Cube D) old)
    (hk : 0 < k) : Type := by
  subst old
  exact src.Selection child hk

/-- The physical receipt of a prescribed selection and row directory at
the scheduled input level. -/
def ReceiptAt (he : old = d+2*src.word) (child : Fin k → PlacedPack D P bits K (Cube D) old)
    (hk : 0 < k) (sel : src.SelectionAt he child hk) (dir : CableSlots (raw child))
    (s : Stage m src.bins.Bin d child) : Prop := by
  subst old
  let selected : src.Selection child hk := sel
  exact Nonempty (src.bins.DenseReceipt e child selected.labels selected.sample dir.number s hk H ν
    src.mean src.motion src.record)

/-- Existence of public selections on every admissible tuple, by the actual
compiled radius chosen by the source template. -/
theorem exists_selectionAt (he : old = d+2*src.word) (hf : src.floor ≤ d) (hk : 0 < k)
    (child : Fin k → PlacedPack D P bits K (Cube D) old) (prep : ∀ i, Catalog.PlacedAt S h (child i)) :
    Nonempty (src.SelectionAt he child hk) := by
  subst old
  obtain ⟨L⟩ := src.bins.exists_childLabels child (fun i => (prep i).sites) (fun i => (prep i).short)
  obtain ⟨ω,hdev⟩ := src.bins.physical_choice src.compiled (src.floor_pos.trans_le hf) hk child L
    (fun i => (prep i).midpoint)
  exact ⟨⟨L,ω,hdev⟩⟩

/-- Install precisely the selection supplied at the scheduled level and
the incoming directory, preserving its physical quantitative witnesses. -/
theorem installAt (he : old = d+2*src.word) (hf : src.floor ≤ d) (hk : 0 < k)
    (child : Fin k → PlacedPack D P bits K (Cube D) old) (prep : ∀ i, Catalog.PlacedAt S h (child i))
    (sel : src.SelectionAt he child hk) (dir : CableSlots (raw child)) :
    ∃ s : Stage m src.bins.Bin d child,
      s.rowCount = dir.rows ∧ (∀ x, (s.slot x).val = (dir.number x).val) ∧
      Nonempty (Stage.Measurements s hk H ν src.mean src.motion) ∧
      (src.ReceiptAt he child hk sel dir s ∧ s.RecordFactor e src.record) ∧
      ∀ q : s.Index e, Catalog.PlacedAt (src.bins.successorSites src.word e) h (s.result e q) := by
  subst old
  let selected : src.Selection child hk := sel
  obtain ⟨s,⟨R⟩⟩ := src.run_selected d hf hk child prep selected.labels selected.sample dir.number selected.bound
  refine ⟨s,?_,?_,⟨R.measure⟩,⟨⟨R⟩,R.records⟩,R.closure⟩
  · rw [R.trace.realizes]; rfl
  · intro x; rw [R.trace.realizes]; rfl

end SourceTemplate

namespace SourcePath

variable (p : SourcePath b e h H ν) (last high : ℕ)

/-- Arithmetic depth agreement between the schedule and the source motion table. -/
theorem stepDepth (i : Fin b) :
    p.asPath.depth last high i.val = p.asPath.depth last high (i.val+1) + 2*(p.pattern i).word :=
  Adaptive.Levels.step_depth (fun j => (p.pattern j).word) _ _ i

variable (before : ∀ (i : Fin b) (c : Fin k → p.asPath.State P bits k last high i.val),
    CableSlots (raw fun j => (c j).val))
variable (after : ∀ (i : Fin b) (c : Fin k → p.asPath.State P bits k last high i.val)
    (s : Stage m (p.pattern i).bins.Bin (p.asPath.depth last high (i.val+1)) (fun j => (c j).val))
    (q : s.Index e), CableSlots (s.result e q).pack)

set_option maxHeartbeats 1200000 in
/-- Choose the exact normalized program for a prescribed public selection
and both actual row directories. Its saved states and all returned receipts
are indexed by the same physical histogram. -/
theorem program_selected (hk : 0 < k) (hf : ∀ i : Fin b, (p.pattern i).floor ≤ p.asPath.depth last high (i.val+1))
    (sel : ∀ (i : Fin b) (c : Fin k → p.asPath.State P bits k last high i.val),
      (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => (c j).val) hk) :
    ∃ F : p.asPath.ProgramAt P bits k last high,
      (∀ i c, (F.stage i c).rowCount = (before i c).rows ∧ ∀ x, ((F.stage i c).slot x).val = ((before i c).number x).val) ∧
      (∀ i c, Nonempty (Stage.Measurements (F.stage i c) hk H ν (p.pattern i).mean (p.pattern i).motion)) ∧
      (∀ (i : Fin b) (c : Fin k → p.asPath.State P bits k last high i.val), (p.pattern i).ReceiptAt (p.stepDepth last high i) (fun j => (c j).val) hk (sel i c)
        (before i c) (F.stage i c) ∧ (F.stage i c).RecordFactor e (p.pattern i).record) ∧
      ∀ i c q, (F.advance i c q).val = ((F.stage i c).result e q).dense ((after i c (F.stage i c) q).number) := by
  refine p.asPath.exists_program_with last high before after hk (fun i c s =>
    (p.pattern i).ReceiptAt (p.stepDepth last high i) (fun j => (c j).val) hk (sel i c) (before i c) s ∧
      s.RecordFactor e (p.pattern i).record) ?_
  intro i c
  exact (p.pattern i).installAt (p.stepDepth last high i) (hf i) hk (fun j => (c j).val)
    (fun j => (c j).property) (sel i c) (before i c)

end SourcePath
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankProfileBirthCharges

/-! # Cumulative costs of the intrinsic origin and terminal programs

Every compressed terminal hook is charged to its own live sewn edge at
that terminal. The origin and terminal work areas have the exact fixed-profile
shape and do not introduce any private factor visit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
  Inherited InheritedBank BankPacket BankJoint BankSite BankCharges CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (a : S)

private noncomputable abbrev L := (output e p bin perm positive first q).layout

variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (binName : S → ℕ)

private noncomputable abbrev fields := raw e p bin perm positive first q a siteID edgeID portID

/-- The entire origin directory has precisely its static template and
the selected auxiliary rectangular capacity. -/
theorem origin_charges :
    let s := originSite e p bin perm positive first q a siteID edgeID portID
    let j := blocks p.layout bin perm m a
    s.staticNodes = staticLoad e first (.inl ()) ∧ s.expandedLoad = volume e j (q a).val (.inl ()) := by
  intro s j
  let x := originWords e (fields e p bin perm positive first q a siteID edgeID portID)
  have hrows : s.rows = (format e first (.inl ())).2.map (RecordCode.read x) ++ [] := by
    simp [s,originSite,Site.rows,format,x,fields,emitted,BankJoint.rows]
    rfl
  have h := s.birth_metrics e (fun _ => 0) first (.inl ()) x [] j (q a).val rfl hrows (by simp) trivial
  refine ⟨by simpa using h.1,?_⟩
  have hw : s.work = volume e j (q a).val (.inl ()) := rfl
  rw [← hw]
  simpa only [bankUses,Nat.add_zero] using h.2

/-- The terminal's actual compact hook rows each fit a distinct gather wire
charged at this exact newly inserted terminal. -/
theorem terminal_hooks_le (t : Fin D × Bool) :
    let site := seedSite e p bin perm positive first q a (.inr (.inl t))
    (hookRows e p bin perm positive first q a siteID edgeID portID binName t).length ≤
      tieRows (L e p bin perm positive first q) (gathered e p bin perm positive first q site) site := by
  intro site
  rw [hookRows_length]
  let G := L e p bin perm positive first q
  let Old := {z : p.layout.Edge // bin z = some (perm t.1 a)}
  let E := {c : G.Edge // gathered e p bin perm positive first q site c ∧ (G.src c = site ∨ G.dst c = site)}
  let side (z : Old) := decide (positive z.val = t.2)
  let edge (z : Old) := seedHook e p bin perm a t.1 z (side z)
  have dst (z : Old) : G.dst (edge z) = site := by
    apply (hook_fields e p bin perm positive first q binName a t.1 z (side z)).2.1.trans
    have he : (if side z then positive z.val else !(positive z.val)) = t.2 := by
      cases hp : positive z.val <;> cases ht : t.2 <;> simp [side,hp,ht]
    rw [he]
    rfl
  let f (z : Old) : E := ⟨edge z,trivial,Or.inr (dst z)⟩
  let recover : G.Edge → Option p.layout.Edge :=
    Sum.elim (Sum.elim (fun z => some z.val.1) (fun z => some z.val.1)) (fun _ => none)
  have back (z : Old) : recover (f z).val = some z.val := by
    change recover (seedHook e p bin perm a t.1 z (side z)) = _
    cases side z <;> rfl
  have inj : Function.Injective f := fun x y h =>
    Subtype.ext (Option.some.inj ((back x).symm.trans ((congrArg (fun z : E => recover z.val) h).trans (back y))))
  exact (Fintype.card_le_of_injective f inj).trans (Nat.le_add_right _ _)

/-- Exact costs of the terminal program before relocation. Every additional
word and guard comes from the actual stable cable-ordered hook row list. -/
theorem terminal_charges (t : Fin D × Bool) :
    let s := terminalSite e p bin perm positive first q a siteID edgeID portID binName t
    let rows := hookRows e p bin perm positive first q a siteID edgeID portID binName t
    let v : TemplateSite e := .inr (.inl t)
    s.staticNodes = staticLoad e first v + 1034*rows.length ∧
      s.expandedLoad = volume e (blocks p.layout bin perm m a) (q a).val v := by
  intro s rows v
  let x := terminalWords e (fields e p bin perm positive first q a siteID edgeID portID) t
  have hrows : s.rows = (format e first v).2.map (RecordCode.read x) ++ rows := by
    simp [s,terminalSite,Site.rows,format,x,fields,emitted,BankJoint.rows,v,rows]
    rfl
  have he : ∀ r ∈ rows, ∃ n w a b, r = .equal n w a b := by
    intro r hr
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨_,_,_,_,rfl⟩
  have h := s.birth_metrics e (fun _ => 0) first v x rows (blocks p.layout bin perm m a) (q a).val
    rfl hrows he trivial
  refine ⟨h.1,?_⟩
  have hw : s.work = volume e (blocks p.layout bin perm m a) (q a).val v := rfl
  rw [← hw]
  simpa only [v,bankUses,Nat.add_zero] using h.2

/-- The actual born terminal fits the cumulative static and expanded charges
propagated in the selected physical history. -/
theorem terminal_within (t : Fin D × Bool) (prior payload : p.layout.Site → ℕ) :
    let s := terminalSite e p bin perm positive first q a siteID edgeID portID binName t
    let site := seedSite e p bin perm positive first q a (.inr (.inl t))
    s.staticNodes ≤ nextPrior e p bin perm positive first q prior site ∧
      s.expandedLoad ≤ nextPayload e p bin perm positive first q payload site := by
  obtain ⟨hs,hv⟩ := terminal_charges e p bin perm positive first q a siteID edgeID portID binName t
  refine ⟨hs.le.trans (Nat.add_le_add_left (Nat.mul_le_mul (by decide : 1034 ≤ 1100) ?_) _),hv.le⟩
  exact terminal_hooks_le e p bin perm positive first q a siteID edgeID portID binName t

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedRoundValue

/-! # Persistent inherited tables at an actual combining round

For the concrete list of clipped bands, hook rows and external-port rows,
the retained private program contracts to the old site's entry of the sewn
pack on every possible local input. Its local extent and representation
invariant can therefore be reused at the next round.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep
open scoped Classical

variable {D m old next np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (name : A → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (v : p.layout.Site)

local notation3 "G₀" => (output e p bin perm positive first q).layout
variable (oldID : p.layout.Edge ↪ Fin old) (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next)
    (portID : P ↪ Fin np)
local notation3 "cuts₀" => layerCuts e p bin perm name positive first q v oldID nextID portID
local notation3 "read₀" => layerRead e p bin perm positive first q v oldID nextID portID

/-- The old-site state installed in this concrete successor branch. -/
noncomputable def retained (s : Site) : Site := s.retain (incoming G₀ (.inl v)) cuts₀

variable (s : Site) (hs : s.incoming = incoming p.layout v) (loc : s.Local)
    (weight : List (Bool × Option ℕ) → K) (models : s.Models p.layout oldID portID v hs weight p.table)

include hs loc in
/-- Every observable choice in the retained state depends only on the enlarged site bank. -/
theorem retained_local : (retained e p bin perm name positive first q v oldID nextID portID s).Local :=
  s.local_retain loc cuts₀ (read₀ ∘ Fin.cast hs)
    ((layer_covers e p bin perm name positive first q v oldID nextID portID).castOld hs)

include loc models in
/-- The value of the retained program, with its physical successor inputs, is the
exact local factor of the field-valued sewn pack. All old private work is summed. -/
theorem retained_read (y : (G₀).Assignment) (x : Ports bits) :
    let state := retained e p bin perm name positive first q v oldID nextID portID s
    state.value weight (successorInput e p bin perm positive first q v nextID portID y x) =
      (G₀).read (output e p bin perm positive first q).table y x (.inl v) := by
  exact value_retain_read e p bin perm positive first q v oldID portID s hs loc weight models
    cuts₀ (read₀ ∘ Fin.cast hs) ((layer_covers e p bin perm name positive first q v oldID nextID portID).castOld hs)
    _ y x (fun k => congrFun (layerRead_inputs e p bin perm positive first q v oldID nextID portID y x) (Fin.cast hs k))

private noncomputable def extendWires {D : ℕ} {P : Type*} {bits : P → ℕ}
    (N : Network D P bits) (v : N.Site) (words : ∀ z : Incident N v, Fin (N.width z.val) → Bool) :
    N.Assignment := fun z k => if h : N.src z = v ∨ N.dst z = v then words ⟨z,h⟩ k else false

private noncomputable def extendPorts {D : ℕ} {P : Type*} {bits : P → ℕ}
    (N : Network D P bits) (v : N.Site) (words : ∀ u : Attached N v, Fin (bits u.val) → Bool) :
    Ports bits := fun u k => if h : N.attach u = v then words ⟨u,h⟩ k else false

include loc models in
/-- The physically constructed successor program realizes the new table on every
local input, including all choices of loop words and zero-width rows. -/
theorem retained_models :
    let state := retained e p bin perm name positive first q v oldID nextID portID s
    state.Models G₀ nextID portID (.inl v) rfl weight (output e p bin perm positive first q).table := by
  intro state z x
  let v' : (G₀).Site := .inl v
  let y := extendWires G₀ v' z
  let ports := extendPorts G₀ v' x
  have hz : (fun u : Incident G₀ v' => y u.val) = z := by
    funext u k
    simp only [y,extendWires,dite_eq_left u.property]
  have hx : (fun u : Attached G₀ v' => ports u.val) = x := by
    funext u k
    simp only [ports,extendPorts,dite_eq_left u.property]
  have hr := retained_read e p bin perm name positive first q v oldID nextID portID s hs loc weight models y ports
  change state.value weight (inputWords G₀ nextID portID v' (fun u => y u.val) (fun u => ports u.val)) =
    (output e p bin perm positive first q).table v' (fun u => y u.val) (fun u => ports u.val) at hr
  rw [hz,hx] at hr
  exact hr

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end
