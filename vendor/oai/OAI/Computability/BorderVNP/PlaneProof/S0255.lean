module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0244
public import OAI.Computability.BorderVNP.PlaneProof.S0240
public import OAI.Computability.BorderVNP.PlaneProof.S0247
public import OAI.Computability.BorderVNP.PlaneProof.S0226
public import OAI.Computability.BorderVNP.PlaneProof.S0234
public import OAI.Computability.BorderVNP.PlaneProof.S0219
public import OAI.Computability.BorderVNP.PlaneProof.S0039
public import OAI.Computability.BorderVNP.PlaneProof.S0227

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TransmissionJointProgram

/-! # Joint advice for the actual selected field or signed processor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine RoutingISA RoutingISA.Pins
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0244 (literalRow_eq)

variable {pc reg k routines R r w a d link n e : ℕ}
variable (physical : Program) (P : TeamOpcode.Program pc reg k routines) (S : SiteData R r reg k w a)
variable (D : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
variable (fit : fitsWith physical reg k r w a R link n e)
variable (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ib hb sb : ℕ)

local notation "start" => freeStartWith physical r k reg w n
local notation "sites" => S.joint D start pack boot geom bootBits geomBits strings
local notation "wired" => wiringWith physical P sites d link n e fit
local notation "fields" => Wiring.processorFields (wired) u pin ext ib hb sb

/-- The real field-valued, or signed, processor with its own program prefix obtains
the same canonical joint image. Its physical prefix length is computed from that program. -/
theorem joint_image_with (room : JointRoom D start a boot geom) :
    JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val (fields) := by
  refine ⟨room, fun j {addr} lo hi => ?_⟩
  have len := room.literal
  let z : Fin a := ⟨addr-start,by omega⟩
  have off : start+z.val = addr := by dsimp only [z]; omega
  have bit := literal_free_getWith physical P sites link n e fit u j pin ext ib hb sb z
  change ((fields).literal j)[start+z.val]? = some (D.literalBit (fun _ =>
    jointHead boot geom (bootBits u) (geomBits u)) strings u.val j.val (start+z.val)) at bit
  rwa [off] at bit

/-- A field processor's private-data directory reads the same literal that contains
the actual weighted program and its signed/field-specific startup parameters. -/
theorem joint_literal_with (room : JointRoom D start a boot geom) (j : Fin r) :
    (fields).literal j = List.ofFn (fun i : Fin D.literal => D.literalBit (wired).literalHead strings u j i) := by
  obtain ⟨pref,len,eq⟩ := literal_splitWith physical P sites link n e fit u j pin ext ib hb sb
  have lf : ((fields).literal j).length = D.literal :=
    (congrArg List.length eq).trans (by rw [List.length_append,List.length_ofFn,len,room.literal])
  apply literalRow_eq (wired) D u j pin ext ib hb sb strings (fields) rfl lf
  intro i hi
  have bs := room.bootStart
  have be := room.bootEnd
  have ge := room.geomEnd
  have im := joint_image_with physical P S D pack boot geom bootBits geomBits strings fit u pin ext ib hb sb room
  exact (im.free j (by omega : start ≤ i.val) i.isLt).trans
    (congrArg some (literalBit_tail D _ _ _ _ _ _ hi))

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchWiredWitness

/-! # Named fine verifier and routes of the actual interior-wired bottom grid

The fixed tree checker, rewired gate table, sparse unary positions and ordered
Cayley paths are retained in the witness. The private assignment type and
the table read at a grid box are computed directly from these objects.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier ParseBatchTrees Prewire VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork
open scoped BigOperators Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    (G : Wiring R r t pins link inner n Edge) (d : Fin n)

/-- The exposed Boolean circuit with the team's actual interior references installed. -/
noncomputable abbrev wiredCircuit (trees : Frame (BatchPins n g n r d) Unit) :=
  Prewire.circuit (projection (Function.uncurry (source G))) (verifier d trees)

/-- The same named parse-count wires inside the new joint private input domain. -/
noncomputable abbrev wiredWeight (j : WeightSites n g r d) : Edge ⊕ (RawPin n g r d ⊕ AuxPin n g r d) :=
  .inr (weightedPin j)

/-- The concrete bounded-degree Boolean equality-fanout layout that is routed. -/
noncomputable abbrev wiredLayout (trees : Frame (BatchPins n g n r d) Unit) :=
  BooleanLayout.layout (wiredCircuit G d trees) (wiredWeight (Edge := Edge) d)

/-- Fine input network in the dimension of the selected deck embedding. -/
noncomputable abbrev wiredFine (D : ℕ) (trees : Frame (BatchPins n g n r d) Unit) :=
  (wiredLayout G d trees).network.inDimension D

omit [Fintype Edge] in
private theorem slotFit : r*publicWidth G ≤ r*n :=
  Nat.mul_le_mul_left r ((Nat.le_add_right (publicWidth G) inner).trans G.fits)

variable (D q depth : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))

/-- The explicitly prescribed cell of a fine site under the full processor-word block stride. -/
noncomputable abbrev finePlace (trees : Frame (BatchPins n g n r d) Unit) :=
  (wiredFine G d D trees).slotPlace finProdFinEquiv (wiredLayout G d trees).distinct_input_leaves order (r*n) (slotFit G)

/-- The certified routes, with their public width and deck diameter. -/
def WiredRoutes (trees : Frame (BatchPins n g n r d) Unit) : Type :=
  Routed (wiredFine G d D trees) (finePlace G d D q depth order trees)
    (step q (depth+2)) (inverse_letter q (depth+2))
    (endpointBudget (r*n) (batchVolume n r) (Fintype.card (Fin q → Deck (depth+2)))) (q*(1+3*depth^3))

/-- Exact pre-placement query identity for the named tree verifier. -/
def RawQueries (state : Fin g) (trees : Frame (BatchPins n g n r d) Unit) : Prop :=
  ∀ x : Fin r → Fin n → Bool, (queryLayout d trees).network.value
    ((queryLayout d trees).tables (BooleanLayout.factor (verifier d trees) unaryWeight)) (fun ij _ => x ij.1 ij.2) =
    ∏ j, labelQuery d state (x j)

/-- Proof witness retaining the actual tree circuit and routes before any
private literal bits are installed. The original checker serves all raw query words. -/
def WiredWitness (state : Fin g) : Type :=
  {p : (trees : Frame (BatchPins n g n r d) Unit) × WiredRoutes G d D q depth order trees //
    RawQueries d state p.1 ∧ (wiredFine G d D p.1).bitVolume ≤ batchVolume n r}

namespace WiredWitness

variable {G d D q depth order} {state : Fin g} (W : WiredWitness G d D q depth order state)

/-- The shared, unmodified tree verifier stored in the witness. -/
def trees : Frame (BatchPins n g n r d) Unit := W.val.1

/-- Its ordered Cayley paths and congestion certificate. -/
def route : WiredRoutes G d D q depth order W.trees := W.val.2

/-- Its raw integral table identity on every input. -/
theorem computes : RawQueries d state W.trees := W.property.1

/-- The volume of its actual internally wired graph. -/
theorem volume : (wiredFine G d D W.trees).bitVolume ≤ batchVolume n r := W.property.2

end WiredWitness

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0247 (degree_eq)

private theorem trivalent_degree {P : Type} [Fintype P] {D : ℕ} (N : Network D P (fun _ => 1)) (tri : N.Trivalent)
    (v : N.Site) : (Finset.univ.filter fun e => N.src e = v).card + (Finset.univ.filter fun e => N.dst e = v).card ≤ 3 := by
  apply le_trans _ (tri.2 v)
  rw [degree_eq N v]
  exact Nat.le_add_right _ _

/-- The prewired mathematical template admits the concrete fine checker and
ordered routes with the full literal slot capacity and the certified volume. -/
theorem exists_wiredWitness (state : Fin g) (s : ℕ) (hn : n = d.val+1) (hg : g ≤ 2*n+s+1)
    (hr : (n+s+2)^24 ≤ r) (hedge : Fintype.card Edge ≤ r*inner) :
    Nonempty (WiredWitness G d D q depth order state) := by
  obtain ⟨trees,compute,size,_⟩ := batched_queries d state hn hg hr
  let M := wiredFine G d D trees
  have hvol : M.bitVolume ≤ batchVolume n r :=
    (rewire_volume (Function.uncurry (source G)) (verifier d trees) (weightedPin (d := d))
      (card_public_private_le G hedge)).trans size
  have hs : Fintype.card M.Site ≤ batchVolume n r :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hvol)
  have ht : M.Trivalent := BooleanLayout.trivalent (wiredCircuit G d trees) (wiredWeight (Edge := Edge) d)
  obtain ⟨rt⟩ := routed_public_slots (step q (depth+2)) finProdFinEquiv order M
    (wiredLayout G d trees).distinct_input_leaves (r*n) (slotFit G) (inverse_letter q (depth+2))
    hs (trivalent_degree M ht) (short_words q depth)
  exact ⟨⟨⟨trees,rt⟩,compute,hvol⟩⟩

namespace WiredWitness

variable {G d D q depth order} {state : Fin g} (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type}

/-- The hidden fine bits of this witness, one bundle of private routed wires per cell. -/
abbrev Hidden := PrivateAssignments position W.route

/-- The canonical private unary entries of the named fine verifier. -/
noncomputable abbrev fineTags :
    (wiredFine G d D W.trees).Tables (Diagonal.CellEntries.Entry (GrammarLabel (Fin n × Bool) (Fin g) n) Gadget) :=
  BooleanLayout.powerTags (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d)

/-- The distinct fine weight vertices, with their true incoming occurrence wire. -/
noncomputable def finePowerSites : PowerSites Unit _ Gadget (Nat.clog 2 (r*(2*d.val+1)+1))
    (wiredFine G d D W.trees) W.fineTags :=
  let p := BooleanLayout.powerSites (Gadget := Gadget) (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d)
  ⟨p.site,p.named,p.other⟩

/-- The actual public grid of the fixed private route. -/
noncomputable abbrev seedGrid :=
  (wiredFine G d D W.trees).cayleyGrid (finePlace G d D q depth order W.trees) position (step q (depth+2))
    (cableWidth (Fin q → Deck (depth+2)) (endpointBudget (r*n) (batchVolume n r) (Fintype.card (Fin q → Deck (depth+2))))
      (q*(1+3*depth^3)))

/-- Its layout equals the public field and cable directory on the fixed full slot stride. -/
theorem seedGrid_eq : W.seedGrid position = wiredGrid G q depth order position :=
  grid_eq_public_slots position (step q (depth+2)) finProdFinEquiv order (wiredFine G d D W.trees)
    (wiredLayout G d W.trees).distinct_input_leaves (r*n) (slotFit G) _ _

/-- At fixed hidden bits, the cell reads precisely the subdivided, conditioned
fine tags on its actual padded crossing channels. -/
noncomputable abbrev seedTags (z : W.Hidden position) :
    (W.seedGrid position).Tables (Diagonal.CellEntries.Entry (GrammarLabel (Fin n × Bool) (Fin g) n) Gadget) :=
  privateGridTags position W.route (fun _ => le_rfl) W.fineTags z

/-- One named exponent occurrence at its actual host cell, read from that cell's
private wires or crossing slices as prescribed by the specific route. -/
noncomputable abbrev seedWords (z : W.Hidden position) :
    PowerWords Unit _ Gadget (Nat.clog 2 (r*(2*d.val+1)+1)) (W.seedGrid position) (W.seedTags position z) :=
  privateGridWords position W.route (fun _ => le_rfl) W.finePowerSites z

/-- Concrete public cell name of the fine unary vertex. Different unary
positions can be stored in the same cell. -/
theorem seedWords_site (z : W.Hidden position)
    (w : Unit × WeightSites n g r d) :
    (W.seedWords (Gadget := Gadget) position z).site w =
      finePlace G d D q depth order W.trees (BooleanLayout.weightSite
        (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) w.2) := rfl

end WiredWitness
end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewAncestry

/-! # Tracing the actual owner of an exterior port through the shortening history

At a parallel node the child number prefixes the saved host. Subdivision
and profile sewing keep each old host at the left summand of the site
type. Storage may then renumber it. These maps identify the host of every
original processor input on the unrenumbered terminal pack as well.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Packing Adaptive CellEntries
open scoped Classical

variable {D : ℕ} {P : Type} {bits : P → ℕ}

/-- The concrete map on original vertices together with the attachment
of every original external port in the retained network. -/
structure Retains (N M : Network D P bits) where
  /-- Address of an original vertex after the layout operation. -/
  site : N.Site ↪ M.Site
  attach : ∀ p, M.attach p = site (N.attach p)

namespace Retains

variable {N M L : Network D P bits}

/-- The original vertex and port addresses. -/
def id (N : Network D P bits) : Retains N N := ⟨.refl _, fun _ => rfl⟩

/-- Compose two stages of the address history. -/
def trans (s : Retains N M) (t : Retains M L) : Retains N L :=
  ⟨s.site.trans t.site,fun p => (t.attach p).trans (congrArg t.site (s.attach p))⟩

/-- The saved live-row layout carries its actual vertex renumbering. -/
def store (s : Storage N M) : Retains N M := ⟨s.site.toEmbedding,s.attach⟩

/-- Initial or inter-epoch geodesic subdivision keeps all old attachments. -/
def subdivide (N : Network D P bits) (routes : N.WireRoutes) : Retains N (N.subdivide routes) :=
  ⟨⟨Sum.inl, Sum.inl_injective⟩,fun _ => rfl⟩

/-- Parallel composition retains each child's address under its own copy number. -/
def parallel {k : ℕ} {N M : Fin k → Network D P bits} (r : ∀ i, Retains (N i) (M i)) :
    Retains (Network.parallel N) (Network.parallel M) :=
  ⟨(Function.Embedding.refl (Fin k)).sigmaMap (fun i => (r i).site),
    fun p => congrArg (Sigma.mk p.1) ((r p.1).attach p.2)⟩

variable {k m d d' : ℕ} [NeZero D] {I B : Type} [Fintype I] [Fintype B] {E : Type*} [Field E]
    (e : PaidIdentity E D m) {child : Fin k → PlacedPack D P bits E I d}

/-- All old external bits attach to the retained vertex in the actual
simultaneous split and profile sewing of the measured step. -/
noncomputable def step (s : PlacedStep m B d' child) (q : s.Index e) :
    Retains (parallelPacks (fun i => (child i).pack)).layout (s.result e q).pack.layout :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => rfl⟩

end Retains

universe u

variable {k m steps : ℕ} [NeZero D] {I E : Type} [Fintype I] [Field E]
    {A : ℕ → Type u} {B : Fin steps → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity E D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) E I (depth n)}
    (F : Adaptive.Program (B := B) e view) (save : ProgramStorage F)

/-- Vertex ancestry on the actual stored state at every attained public history. -/
noncomputable def savedAncestry :
    (n : ℕ) → (hn : n ≤ steps) → (a : Leaves k (A 0) n) →
    (q : (F.system.histories n hn a).Index) →
    Retains (parallelLeaves (fun x => (view 0 x).pack) n a).layout (view n (Replay.state F n hn a q)).pack.layout
  | 0, _, _, _ => Retains.id _
  | n+1, hn, a, q => by
    let hj := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => Replay.state F n hj.le (a j) (q.1 j)
    exact (Retains.parallel fun j => savedAncestry n hj.le (a j) (q.1 j)).trans
      ((Retains.step e (F.step i c) q.2).trans (Retains.store (save i c q.2)))

/-- The last step is read before its storage renumbering. Earlier steps
follow the attained saved rows. -/
noncomputable def executedAncestry :
    (n : ℕ) → (hn : n ≤ steps) → (a : Leaves k (A 0) n) →
    (q : (F.system.histories n hn a).Index) →
    Retains (parallelLeaves (fun x => (view 0 x).pack) n a).layout
      (F.executed n ((F.system.histories n hn a).term q)).pack.layout
  | 0, _, _, _ => Retains.id _
  | n+1, hn, a, q => by
    let hj := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => Replay.state F n hj.le (a j) (q.1 j)
    exact (Retains.parallel fun j => savedAncestry F save n hj.le (a j) (q.1 j)).trans
      (Retains.step e (F.step i c) q.2)

/-- Flattening changes the public names of the ports in both networks;
the retained hosts have the same addresses. -/
def Retains.flat {R : Type*} {n : ℕ} {source target : Pack D (Port k P n) (width bits k n) R}
    (r : Retains source.layout target.layout) :
    Retains (flattenPack n source).layout (flattenPack n target).layout :=
  ⟨r.site,fun z => r.attach ((portEquiv k P n).symm z)⟩

/-- Terminal ancestry in the flat order of the original input array,
on the same physical output used by the geometric estimates. -/
noncomputable def terminalAncestry (a : Fin (k^steps) → A 0) (q : F.Hist a) :
    Retains (flattenPack steps (parallelLeaves (fun x => (view 0 x).pack) steps
      (leavesEquiv k (A 0) steps a))).layout (flattenPack steps (F.terminal a q).pack).layout :=
  (executedAncestry F save steps le_rfl (leavesEquiv k (A 0) steps a) q).flat

section FlatNames

variable {k : ℕ} {X R : Type*} (leaf : X → Pack D P bits R)

/-- The nested disjoint union of the initial sites has the same row-major
leaf numbers as the flat physical array. -/
def originalNames : (n : ℕ) → (flat : Fin (k^n) → X) →
    (parallelLeaves leaf n (leavesEquiv k X n flat)).layout.Site ≃
      (parallelPacks fun i => leaf (flat i)).layout.Site
  | 0, flat => (Equiv.uniqueSigma fun i : Fin 1 => (leaf (flat i)).layout.Site).symm
  | n+1, flat =>
    (Equiv.sigmaCongrRight fun i : Fin k => originalNames n (fun j => flat (copyIndex k n (i,j)))).trans
      (Equiv.sigmaAssocProd.symm.trans (Equiv.sigmaCongrLeft (β := fun i => (leaf (flat i)).layout.Site) (copyIndex k n)))

omit [NeZero D] in
/-- The nested parallel attachment maps to the original host of that flat
leaf, including when many different slots occupy the same vertex. -/
theorem originalNames_attach (n : ℕ) (flat : Fin (k^n) → X) (p : Port k P n) :
    originalNames leaf n flat ((parallelLeaves leaf n (leavesEquiv k X n flat)).layout.attach p) =
      (parallelPacks fun i => leaf (flat i)).layout.attach (portEquiv k P n p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases p with ⟨i,p⟩
    let a := fun j => flat (copyIndex k n (i,j))
    exact congrArg (fun z : (j : Fin (k^n)) × (leaf (a j)).layout.Site =>
      (⟨copyIndex k n (i,z.1),z.2⟩ : (parallelPacks fun l => leaf (flat l)).layout.Site))
      (ih a p)

/-- The site map from the original flat input packs to the identically
ordered public ports of the flattened tree. -/
def flatOriginal (n : ℕ) (flat : Fin (k^n) → X) :
    Retains (parallelPacks fun i => leaf (flat i)).layout
      (flattenPack n (parallelLeaves leaf n (leavesEquiv k X n flat))).layout where
  site := (originalNames leaf n flat).symm.toEmbedding
  attach z := by
    let eqv := originalNames leaf n flat
    apply eqv.injective
    change eqv ((parallelLeaves leaf n (leavesEquiv k X n flat)).layout.attach ((portEquiv k P n).symm z)) =
      eqv (eqv.symm ((parallelPacks fun i => leaf (flat i)).layout.attach z))
    rw [eqv.apply_symm_apply]
    exact (originalNames_attach leaf n flat _).trans (congrArg _ ((portEquiv k P n).apply_symm_apply z))

end FlatNames

/-- The final physical site map from the genuinely flat array of original
leaf packs to the measured terminal output of this exact history. -/
noncomputable def terminalHosts (a : Fin (k^steps) → A 0) (q : F.Hist a) :
    Retains (parallelPacks fun i => (view 0 (a i)).pack).layout
      (flattenPack steps (F.terminal a q).pack).layout :=
  (flatOriginal (fun x => (view 0 x).pack) steps a).trans (terminalAncestry F save a q)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenSiteProgram

/-!
# Initial states and the terminal catalog of a prepared site epoch

Site inputs enter the actual K-ary program by geodesic equality subdivision.
The output at each attained history is the same placed pack stored in the
prepared program. Its relative sites and short charged lengths consequently
supply the final finite segment catalog needed for the rounding motion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Cover Epoch Round Catalog Packing
open scoped Classical

variable {I P : Type} [Fintype I] {D m b k : ℕ} [NeZero D] {K : Type*} [Field K]
    {bits : P → ℕ} {e : PaidIdentity K D m} {h H ν L : ℝ}
    (path : StagePath b e I h H ν)

/-- Transporting the depth index retains the same site and move record. -/
def reindexRoutes {a z : ℕ} (he : a = z) {p : Pack D P bits K} (routes : SiteRoutes p I a L) : SiteRoutes p I z L :=
  he ▸ routes

omit [NeZero D] [Field K] in
/-- Reindexing does not alter the underlying actual routes or sites. -/
theorem reindexRoutes_heq {a z : ℕ} (he : a = z) {p : Pack D P bits K} (routes : SiteRoutes p I a L) :
    HEq (reindexRoutes he routes) routes := by cases he; rfl

omit [NeZero D] [Field K] in
/-- The initial site potential is invariant under this relabeling of the integer depth. -/
theorem reindexRoutes_potential {a z : ℕ} (he : a = z) {p : Pack D P bits K} (routes : SiteRoutes p I a L) (w : ℝ) :
    (reindexRoutes he routes).potential w = routes.potential w := by cases he; rfl

/-- Realize the zero stage by subdividing each input's actual valued pack.
The sites and their original costs are retained on this same leaf tuple. -/
theorem StagePath.initial_leaves (hh : 0 < h) :
    ∃ floor : ℕ, ∀ {k : ℕ} {P : Type} {bits : P → ℕ} (w : ℝ) last high, path.depths last high 0 = high → floor ≤ high+1 →
    path.catalog 0 = SiteRoutes.startingSites I L h →
    ∀ (input : Fin (k^b) → Pack D P bits K) (routes : ∀ i, SiteRoutes (input i) I high L),
      ∃ flat : Fin (k^b) → path.State P bits k last high 0,
      ∃ initial : ∀ i, InitialSites (flat i).val L hh,
        (∀ i, (initial i).pack = input i) ∧ (∀ i, (initial i).routes.potential w = (routes i).potential w) ∧
        (∀ i, HEq (initial i).routes (routes i)) := by
  obtain ⟨floor,init⟩ := SiteRoutes.initial_placedAt (L := L) I hh
  refine ⟨floor,?_⟩
  intro k P bits w last high hstart hfloor hc input routes
  let before := path.depths last high 0
  let r (i) : SiteRoutes (input i) I before L := reindexRoutes hstart.symm (routes i)
  let f (i) : path.State P bits k last high 0 := ⟨(r i).initialPlacedPack hh, by
    rw [hc]
    exact init before (hfloor.trans_eq (congrArg (·+1) hstart.symm)) (r i)⟩
  exact ⟨f,fun i => ⟨input i,r i,rfl⟩,fun _ => rfl,fun i => reindexRoutes_potential _ _ w,fun i => reindexRoutes_heq _ _⟩

/-- On a directly stored program the executed network is exactly the stored
network, including its site positions and charged midpoints. -/
theorem Program.executed_eq_state {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view)
    (stored : ∀ i c q, view (i.val+1) (F.advance i c q) = (F.step i c).result e q)
    (n : ℕ) (z : (F.system.layer n).Name) : F.executed n z = view n ((F.system.layer n).state z) := by
  cases n with
  | zero => rfl
  | succ j => exact (stored ⟨j,z.2.1.down⟩ (fun i => (F.system.layer j).state (z.1 i)) z.2.2).symm

/-- The terminal relative catalog is selected before the fan-in, the absolute
levels, all leaf packs, and all their public histograms. -/
theorem StagePath.terminal_catalog (hh : 2*h ≤ 1/4) :
    ∃ V : Set (SegmentType I), V.Finite ∧
    ∀ {k : ℕ} {P : Type} {bits : P → ℕ} (last high : ℕ)
      (F : Program (B := fun i => (path.pattern i).Bin) e
        (fun n (p : path.State P bits k last high n) => p.val)),
      (∀ i c q, (F.advance i c q).val = (F.step i c).result e q) →
      ∀ (flat : Fin (k^b) → path.State P bits k last high 0) (i : F.Hist flat), FitsCatalog (F.terminal flat i) V (1/4) := by
  obtain ⟨V,hV,h⟩ := finite_segments (path.catalog b).finite_toSet (2*h)
  refine ⟨V,hV,?_⟩
  intro k P bits last high F stored flat i
  let z := (F.system.histories b le_rfl (leavesEquiv k (path.State P bits k last high 0) b flat)).term i
  let state := (F.system.layer b).state z
  have he : F.terminal flat i = state.val := F.executed_eq_state stored b z
  rw [he]
  have hs := state.property
  intro c
  obtain ⟨act,distinct⟩ := (state.val.active_iff c.val).mp c.property
  have short := hs.short _ act
  exact ⟨short.trans hh,h _ _ _ (hs.sites _) (hs.sites _) distinct short⟩

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochRoundFlatSites

/-!
# Flattening the external ports of an actual output at sites

The row-major port equivalence gives the ordinary site pack for the next
epoch. Its entire integral site routing, width and endpoint populations
are transported exactly. In the record count the only relabelled summands
are the external port descriptors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Crossing BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

variable {I P : Type} [Fintype I] {D k b d : ℕ} {L : ℝ} {bits : P → ℕ} {R : Type*}
variable {p : Pack D (Port k P b) (width bits k b) R} (s : SiteRoutes p I d L)

/-- Integral routes on the ordinary flat external port list of this site pack. -/
noncomputable def flatten : SiteRoutes (flattenPack b p) I d L where
  origin := s.origin
  active := s.active
  step := s.step
  aligned := s.aligned

/-- Source and destination addresses and incident widths are the original ones. -/
theorem flatten_width_incidence :
    s.flatten.nonlocalWidth = s.nonlocalWidth ∧ s.flatten.incidence = s.incidence ∧
    s.flatten.incidenceConcentration = s.incidenceConcentration := ⟨rfl,rfl,rfl⟩

/-- Flattening the external labels preserves the exact site potential. -/
theorem flatten_potential (weight : ℝ) : s.flatten.potential weight = s.potential weight := rfl

/-- A free port labelled by its flat row-major index still attaches to the same site. -/
theorem flatten_port_site (z : Port k P b) :
    s.flatten.site ((flattenPack b p).layout.attach (portEquiv k P b z)) = s.site (p.layout.attach z) := by
  change s.site (p.layout.attach ((portEquiv k P b).symm ((portEquiv k P b) z))) = _
  rw [Equiv.symm_apply_apply]

/-- All descriptor and expanded record counts agree, even for an arbitrary set of sites. -/
theorem flatten_records [Fintype P] [Fintype (Port k P b)] (p : Pack D (Port k P b) (width bits k b) R)
    (ex : Bool) (prior payload : p.layout.Site → ℕ) (test : p.layout.Site → Prop) :
    localRecords (flattenPack b p).layout ex prior payload test = localRecords p.layout ex prior payload test := by
  classical
  unfold localRecords testedWidth
  apply congrArg₂ Nat.add rfl
  rw [← Equiv.sum_comp (portEquiv k P b) (fun z => if test ((flattenPack b p).layout.attach z)
    then recordCost ex (bits z.2) else 0)]
  apply sum_congr rfl
  intro z _
  change (if test (p.layout.attach ((portEquiv k P b).symm ((portEquiv k P b) z))) then
      recordCost ex (bits ((portEquiv k P b z).2)) else 0) = _
  rw [Equiv.symm_apply_apply,← width_portEquiv bits k b z]

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSpecializedFlatReplay

/-! # Flat, field-specialized output on the chosen public histories

The last physical move is read on its unrenumbered output. Prior nodes may
store their edges in any prescribed order. The flat output ports and every
original power-word position use the same copy permutation as the reference
epoch. For public systems which include dense ordering in the transition
itself, the stored flat terminal is also available directly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Replay
open Crossing Shortening Adaptive Packing PlacedStep
open scoped BigOperators Classical

universe u

variable {k steps exp D : ℕ} {P Team Param Gadget E : Type}
  [Fintype Team] [Fintype Param] [Field E] {bits : P → ℕ} {A : ℕ → Type u}

/-- Finiteness of the flat replay input ports, independent of the scalar field. -/
local instance specializedFlatBatchFinite {n : ℕ} : Fintype (Port k Team n) := batchFinite k Team n

/-- Flatten the ports of a network independently of any scalar table. -/
abbrev flatLayout (n : ℕ) (M : Network D (Port k P n) (width bits k n)) :=
  (flattenPack n (⟨M, fun _ _ _ => ()⟩ : Pack D _ _ Unit)).layout

variable (S : System k steps A) (net : ∀ n, A n → Network D (Port k P n) (width bits k n))
  (move : PublicTransition S net Team Param Gadget exp)

/-- Flatten a prescribed public system's actual stored terminal layout, preserving
the exact row-major leaf label on every unary power word. -/
noncomputable def publicFlat (n : ℕ) (hn : n ≤ steps) (a : Fin (k ^ n) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (net 0 (a j)))
    (q : (S.histories n hn (leavesEquiv k _ n a)).Index) :
    Tracked (Fin (k ^ n) × Team) Param Gadget exp
      (flatLayout n (net n ((S.layer n).state ((S.histories n hn (leavesEquiv k _ n a)).term q)))) := by
  let s := publicReplay S net move n hn _ (flatInputs _ n a t) q
  exact ⟨s.flat.tags, s.flat.words.relabel (portEquiv k Team n).symm⟩

/-- The physical stored flat terminals of any exact public transition give the
full input product, even when the public choices and scalar evaluation live
over different fields. -/
theorem publicFlat_sum (values : Gadget → E) (exactMove : PublicTransition.Exact S net move values)
    (n : ℕ) (hn : n ≤ steps) (a : Fin (k ^ n) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (net 0 (a j)))
    (x : Ports (fun q : Fin (k ^ n) × P => bits q.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((publicFlat S net move n hn a t q).valued values).tensor x := by
  exact (flat_input_value (net 0) values n a t x).symm.trans
    (sum_publicReplay S net move values exactMove n hn _ (flatInputs _ n a t) (nestedPorts bits k n x))

variable {m : ℕ} [NeZero D] {I K : Type} [Fintype I] [Field K]
  {B : Fin steps → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ} {e : PaidIdentity K D m}
  {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Adaptive.Program (B := B) e view) (save : ProgramStorage F) (y : e.Entry → E)
  (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
    MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

/-- Specialized private entries just before the storage permutation of the last
round, on the reference program's true geometric output layout. -/
noncomputable def specializedExecuted :
    (n : ℕ) → (hn : n ≤ steps) → (a : Leaves k (A 0) n) →
      Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a →
      (q : (F.system.histories n hn a).Index) →
      Tracked (Port k Team n) Param Gadget exp (F.executed n ((F.system.histories n hn a).term q)).pack.layout
  | 0, _, _, t, _ => t
  | n+1, hn, a, t, q => by
    let hj := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => state F n hj.le (a j) (q.1 j)
    exact Tracked.specializedOutput e y hy pos (F.step i c)
      (fun j => specializedReplay F save y hy pos n hj.le (a j) (t j) (q.1 j)) q.2

/-- The actually saved state and the actually executed final move have the same
conditioned tensor at every fixed profile, despite any cable renumbering. -/
theorem specializedExecuted_tensor (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (t : Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a)
    (q : (F.system.histories n hn a).Index) (values : Gadget → E) (x : Ports (width bits k n)) :
    ((specializedReplay F save y hy pos n hn a t q).valued values).tensor x =
      ((specializedExecuted F save y hy pos n hn a t q).valued values).tensor x := by
  cases n with
  | zero => rfl
  | succ n =>
    let hj := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => state F n hj.le (a j) (q.1 j)
    exact Storage.tracked_tensor (save i c q.2) _ values x

/-- The specialized tagged terminal summand on the chosen physical histogram,
flattened with exactly the public epoch's row-major external port order. -/
noncomputable def specializedTerminal (a : Fin (k ^ steps) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout) (q : F.Hist a) :
    Tracked (Fin (k ^ steps) × Team) Param Gadget exp (flattenPack steps (F.terminal a q).pack).layout := by
  let s := specializedExecuted F save y hy pos steps le_rfl (leavesEquiv k _ steps a) (flatInputs _ steps a t) q
  exact ⟨s.flat.tags, s.flat.words.relabel (portEquiv k Team steps).symm⟩

/-- Summing the specialized flat tensors over exactly the reference-field
histories preserves the entire formal polynomial on each external input. -/
theorem specializedTerminal_sum (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (a : Fin (k ^ steps) → A 0) (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout)
    (x : Ports (fun q : Fin (k ^ steps) × P => bits q.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ q : F.Hist a, ((specializedTerminal F save y hy pos a t q).valued values).tensor x := by
  let leaf := fun a => (view 0 a).pack.layout
  let tree := leavesEquiv k _ steps a
  let t' := flatInputs leaf steps a t
  refine (flat_input_value leaf values steps a t x).symm.trans ?_
  refine (sum_specializedReplay F save y hy pos values lookup steps le_rfl tree t' (nestedPorts bits k steps x)).trans ?_
  apply Finset.sum_congr rfl
  intro q _
  exact specializedExecuted_tensor F save y hy pos steps le_rfl tree t' q values (nestedPorts bits k steps x)

end Diagonal.CellEntries.Replay

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenCompiledAt

/-!
# Calibrating the compiled pack choices before the cover depth

The deviation coefficient belongs to the count-bank selector itself. The
same coefficient, denominator and gate-size constants work at every positive
cover depth. Encoding the actual candidate populations supplies the selector
with a concrete table and gives physical samples read from its trace wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Cover.AddressCircuit Hecke Epoch PackMotions Packing Framed Crossing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- Canonical order of the sign-vector coordinates used by the selector's address wires. -/
noncomputable abbrev factorEnum (D : ℕ) := (Fintype.equivFin (Cube D)).symm

/-- Canonical order of all permutation and Hecke-word tuples at the given cutoff. -/
noncomputable abbrev candidateEnum (D n : ℕ) :=
  (Fintype.equivFin (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)).symm

/-- The selector's candidate-count input wires. -/
abbrev SelectionTables (n l w k : ℕ) :=
  PackTables B.Bin (Fintype.card (Cube D)) l (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)) w k

/-- The final count bank and the selected flags and keys for all children. -/
abbrev SelectionPins (n l w k : ℕ) :=
  PackTracePins B.Bin (Fintype.card (Cube D)) l (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)) w k

/-- A physical sample trace for one actual table and one literal selector circuit. -/
def PhysicalTrace {n d w k : ℕ} {Port : Type} {bits : Port → ℕ} {K : Type u}
    (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (f : Frame (B.SelectionTables n (d+1) w k) (B.SelectionPins n (d+1) w k))
    (z : B.SelectionTables n (d+1) w k → Bool) (hk : 0 < k) (N : ℕ) : Prop :=
  let input := fun i => (child i).pack
  let tags := B.tag (d := d+1) (n := n) input (fun i => (child i).active) L.kind L.lift
  ∃ (choice : Fin k → Fin (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)))
    (deck : Fin k → Fin (Fintype.card (Cube D)) → Deck (d+1)),
    let ω := fun i => deckSample (factorEnum D) (candidateEnum D n) (choice i,deck i)
    (∀ i j, f.eval z (.inr (i,.inl j)) = true ↔ j = choice i) ∧
    (∀ i b, f.eval z (.inr (i,.inr b)) = keyWord _ (d+1) (deck i) b) ∧
    (∀ b g, ParseBatchSort.value (fun s => f.eval z (.inl (.inl (b,g,s)))) =
      SeedIntervals.count (parallelPacks input).layout (jointBin input tags ω) (g ∘ (factorEnum D).symm,b)) ∧
    B.SampleDeviation child L ω hk N

/-- The common positive denominator, gate-size constants and selector specification for
the deviation coefficient fixed at preparation time. -/
def CompiledAt (n N : ℕ) : Prop :=
  ∃ P C e : ℕ, 0 < P ∧ ∀ d k w : ℕ, 0 < d → ∀ hk : 0 < k, P < 2^w →
    ∃ f : Frame (B.SelectionTables n (d+1) w k) (B.SelectionPins n (d+1) w k),
      f.size ≤ 1+k*(Fintype.card (Cube D → Deck (d+1))*C*(d+1+w+1)^e) ∧
      ∀ {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
        (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child)),
        (∀ i c, (child i).active c = true → dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
          dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) →
        ∀ (z : B.SelectionTables n (d+1) w k → Bool) (H : ℕ),
          let counts := B.deckCounts (d := d+1) (fun i => (child i).pack) (fun i => (child i).active)
            L.kind L.lift (factorEnum D) (candidateEnum D n)
          tableCount z = counts → (∀ i j b g, counts i j b g ≤ H) →
          packRunWidth (Fintype.card (Cube D → Deck (d+1))) P k H ≤ w →
          B.PhysicalTrace child L f z hk N

/-- A single deviation coefficient is realized by the compiled physical selector on all depths. -/
theorem exists_compiledAt (n : ℕ) : ∃ N : ℕ, CompiledAt.{u} B n N := by
  obtain ⟨N,P,C,e,hP,h⟩ := B.compiledChildSample_frames (factorEnum D) (candidateEnum D n)
  refine ⟨N,P,C,e,hP,?_⟩
  intro d k w hd hk hw
  obtain ⟨f,hsize,run⟩ := h d k w hd hk hw
  exact ⟨f,hsize,fun child L hm z H hz hb hf => run child L hm z H hz hb hf⟩

/-- Read the actual physical samples and count bank from a sufficiently wide encoded
table. The width is positive and the frame is the one supplied by the calibrated selector. -/
theorem physical_trace {n N d k : ℕ} (compiled : CompiledAt.{u} B n N) (hd : 0 < d) (hk : 0 < k)
    {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (hm : ∀ i c, (child i).active c = true → dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
      dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) :
    ∃ w > 0, ∃ f : Frame (B.SelectionTables n (d+1) w k) (B.SelectionPins n (d+1) w k),
      ∃ z : B.SelectionTables n (d+1) w k → Bool,
        tableCount z = B.deckCounts (d := d+1) (fun i => (child i).pack) (fun i => (child i).active)
          L.kind L.lift (factorEnum D) (candidateEnum D n) ∧ B.PhysicalTrace child L f z hk N := by
  obtain ⟨P,C,e,hP,make⟩ := compiled
  let counts := B.deckCounts (d := d+1) (fun i => (child i).pack) (fun i => (child i).active)
    L.kind L.lift (factorEnum D) (candidateEnum D n)
  let cell := fun x : Fin k × _ × B.Bin × _ => counts x.1 x.2.1 x.2.2.1 x.2.2.2
  let H := Finset.univ.sup cell
  have cap i j b g : counts i j b g ≤ H := Finset.le_sup (f := cell) (Finset.mem_univ (i,j,b,g))
  let V := Fintype.card (Cube D → Deck (d+1))
  let w := Cover.AddressCircuit.packWidth V P k H
  obtain ⟨den,room,fits⟩ := packWidth_fits V P k H
  have wp : 0 < w := by
    by_contra! he
    have h0 : w = 0 := Nat.eq_zero_of_le_zero he
    change P < 2^w at den
    rw [h0,pow_zero] at den
    omega
  obtain ⟨f,_,run⟩ := make d k w hd hk den
  let word (i j b g) := (ParseBatchCounts.numberWords w).symm ⟨counts i j b g,(cap i j b g).trans_lt room⟩
  let z : B.SelectionTables n (d+1) w k → Bool := fun x => word x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  have hz : tableCount z = counts := by
    funext i j b g
    exact ParseBatchCounts.value_encode (w := w) ⟨counts i j b g,(cap i j b g).trans_lt room⟩
  exact ⟨w,wp,f,z,hz,run child L hm z H hz cap fits⟩

/-- Existence of physical samples at the calibrated coefficient, obtained by decoding
the literal selection circuit on the actual population table. -/
theorem physical_choice {n N d k : ℕ} (compiled : CompiledAt.{u} B n N) (hd : 0 < d) (hk : 0 < k)
    {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (hm : ∀ i c, (child i).active c = true → dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
      dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) :
    ∃ ω, B.SampleDeviation child L ω hk N := by
  obtain ⟨_,_,_,_,_,j,g,_,_,_,dev⟩ := B.physical_trace compiled hd hk child L hm
  exact ⟨fun i => deckSample (factorEnum D) (candidateEnum D n) (j i,g i),dev⟩

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenDenseSourceReceipts

/-!
# Joint receipt for the actual public sorting and motion selection

For any decoded endpoint labels and any samples certified by the public
deviation test, the same installed sorted network carries the geometric
trace, quantitative row inputs, per-tile record bound and next catalog.
This holds uniformly before its fan-in, wire widths and quotient level
are supplied.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Filter
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical Topology BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (e : PaidIdentity K D m)
variable {k d n rows : ℕ} {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
    (slot : (raw child).layout.Edge ↪ Fin rows)

/-- Evidence on one installed network for the exact source labels, Hecke
samples, and stable row names that produced it. -/
structure DenseReceipt (s : Stage m B.Bin d child) (hk : 0 < k) (H ν u v : ℝ) (C : ℕ) where
  /-- Public motion, old positions and canonical chart of this actual step. -/
  trace : B.DenseTrace child L ω slot s
  /-- Its physical row measurements at the common saving scale. -/
  measure : Stage.Measurements s hk H ν u v
  /-- One bound for all predecessor site payloads and all attained profiles. -/
  records : s.RecordFactor e C
  /-- Every actual output, including its midpoint positions, meets the successor catalog. -/
  closure : ∀ q : s.Index e, Catalog.PlacedAt (B.successorSites n e) h (s.result e q)

set_option maxHeartbeats 1400000 in
/-- After the catalog fixes the word cutoff, choose the depth, record and
mean constants once. Every computed sample satisfying (6.2) gives a joint
receipt on the sorted network, without choosing new labels or a new motion. -/
theorem eventually_dense_receipts {H ν θ : ℝ} (hm : 0 < m) (hh : 0 ≤ h) (hH : h ≤ H)
    (ht : 0 ≤ θ) (hθ : θ ≤ ν) (hsafe : θ ≤ 4) (hη : η ≤ θ/4) :
    ∀ᶠ n in atTop, ∃ floor C : ℕ, ∃ u : ℝ, 0 ≤ u ∧ 0 < floor ∧ ∀ d ≥ floor,
      ∀ {k rows : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n)),
      (∀ i, Catalog.PlacedAt S h (child i)) →
      ∀ (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
      (slot : (raw child).layout.Edge ↪ Fin rows) (v : ℝ), B.SampleDeviation child L ω hk v →
      ∃ s : Stage m B.Bin d child, Nonempty (B.DenseReceipt e child L ω slot s hk H ν u v C) := by
  filter_upwards [B.eventually_dense_samples (K := K) hh hη] with n install
  obtain ⟨l,u,hu,run⟩ := install
  obtain ⟨C,records⟩ := B.dense_result_localRecords e n hm hh ht
  refine ⟨max 1 l,C,u,hu,(by omega),?_⟩
  intro d hd k rows hk P bits child hchild L ω slot v dev
  obtain ⟨s,⟨trace⟩,⟨small⟩⟩ := run d ((le_max_right ..).trans hd) (m := m) hk child L ω slot v dev
  have moved : s.placed.old = movedOld (fun i => (child i).pack) ω (childSites child) := by
    rw [trace.realizes]; exact trace.moved
  have chart : s.placed.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart := by
    rw [trace.realizes]; exact trace.chart
  have project : s.placed.project = fun a => tileProject a.1 := by
    rw [trace.realizes]; exact trace.project
  let wide : Stage.Measurements s hk H ν u v :=
    {small with fits := s.placed.fits_mono s.input s.label s.perm s.orient hH hθ small.fits}
  exact ⟨s,⟨⟨trace,wide,records d (by omega) hk child s ω moved small,fun q =>
    B.dense_result_catalog child s ω e (fun i => (hchild i).sites) moved chart project hsafe small.fits q⟩⟩⟩

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenDenseSiteHistory

/-!
# Exact terminal histograms after dense storage

A normalized program returns the publicly stored layout, with the same
external ports and valued tensor as the attained sorted crossing. Its
terminal history directly enumerates these stored networks. When storage
is a dense reindexing, their tracked midpoints remain canonical.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Shortening Packing Adaptive
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] {bits : P → ℕ}
variable {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ} {e : PaidIdentity K D m}
variable {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}

omit [NeZero D] [Field K] in
/-- Saving the output in its sparse public slots preserves the canonical midpoint convention. -/
theorem canonical_dense {d rows : ℕ} (p : PlacedPack D P bits K I d)
    (slot : p.pack.layout.Edge ↪ Fin rows) (hc : p.canonical) : (p.dense slot).canonical := by
  intro e
  obtain ⟨x,rfl⟩ := (Names.denseSlot p.pack.layout slot).surjective e
  rw [(p.dense_marks slot x).2,(p.dense_endpoints slot x).1,(p.dense_endpoints slot x).2]
  exact hc x

namespace Program

variable (F : Program (B := B) e view)

/-- Histograms attained above this actual tuple of publicly ordered leaves. -/
abbrev Hist (flat : Fin (k^b) → A 0) := (F.system.histories b le_rfl (leavesEquiv k (A 0) b flat)).Index

/-- The terminal public state and its site placement, after the actual dense save. -/
noncomputable def terminal (flat : Fin (k^b) → A 0) (i : F.Hist flat) :=
  view b ((F.system.layer b).state ((F.system.histories b le_rfl (leavesEquiv k (A 0) b flat)).term i))

/-- All attained terminal layouts, flattened on the public free labels, preserve the full input tensor. -/
theorem terminal_tensor (flat : Fin (k^b) → A 0) (x : Ports fun z : Fin (k^b) × P => bits z.2) :
    (parallelPacks (fun i => (view 0 (flat i)).pack)).tensor x =
      ∑ i : F.Hist flat, (flattenPack b (F.terminal flat i).pack).tensor x :=
  F.system.tensor_flatHistories _ F.exact b le_rfl flat x

/-- A positive-stage saved state obtained by reindexing the selected sorted output
has the canonical midpoint used in the final rounded-width theorem. -/
theorem saved_canonical
    (slots : ∀ (j : Fin b) (c : Fin k → A j.val) (q : (F.stage j c).Index e),
      Σ r : ℕ, ((F.stage j c).result e q).pack.layout.Edge ↪ Fin r)
    (store : ∀ j c q, view (j.val+1) (F.advance j c q) =
      ((F.stage j c).result e q).dense (slots j c q).2)
    (j : Fin b) (c : Fin k → A j.val) (q : (F.stage j c).Index e) :
    (view (j.val+1) (F.advance j c q)).canonical := by
  exact (congrArg PlacedPack.canonical (store j c q)).mpr (canonical_dense _ _ (fun _ => rfl))

/-- Every attained final history has its canonical geometric midpoint if the last
state was saved by reindexing its true sorted profile. -/
theorem terminal_canonical (hb : 0 < b)
    (store : ∀ (j : Fin b) (c : Fin k → A j.val) (q : (F.stage j c).Index e),
      (view (j.val+1) (F.advance j c q)).canonical)
    (flat : Fin (k^b) → A 0) (i : F.Hist flat) : (F.terminal flat i).canonical := by
  cases b with
  | zero => omega
  | succ j =>
    let z := (F.system.histories (j+1) le_rfl (leavesEquiv k (A 0) (j+1) flat)).term i
    exact store ⟨j,z.2.1.down⟩ (fun a => (F.system.layer j).state (z.1 a)) z.2.2

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end
