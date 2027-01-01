module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0259
public import OAI.Computability.BorderVNP.PlaneProof.S0280
public import OAI.Computability.BorderVNP.PlaneProof.S0260
public import OAI.Computability.BorderVNP.PlaneProof.S0236
public import OAI.Computability.BorderVNP.PlaneProof.S0250
public import OAI.Computability.BorderVNP.PlaneProof.S0255
public import OAI.Computability.BorderVNP.PlaneProof.S0279
public import OAI.Computability.BorderVNP.PlaneProof.S0093
public import OAI.Computability.BorderVNP.PlaneProof.S0124
public import OAI.Computability.BorderVNP.PlaneProof.S0281

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicWordRange

/-!
# The actual depth and sorting logarithms of a public stage

For stable row capacities bounded by the processor address range, the canonical
binary width holds every pointer and every multiplied population. The measured
congruence depth, product-address encoding, site catalog and optional pointer
bits then meet the common width hypotheses of the public histogram compiler.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Cover.AddressCircuit Epoch TeamScales PublicSegments PublicPopulation
open scoped Classical

/-- A checked population count from any bin is bounded by the expanded load
on the complete set of physical old sites. -/
theorem count_words {D : ℕ} {P T : Type*} {A : Type} [Fintype P] [Fintype T] {bits : P → ℕ}
    (N : Crossing.Network D P bits) (tile : N.Site → T) (prior payload : N.Site → ℕ) (cap μ V E : ℕ)
    (hc : ∀ t, localRecords N true prior payload (fun v => tile v=t) ≤ cap)
    (bin : N.Edge → Option A) (a : A) :
    μ * SeedIntervals.count N bin a < 2^wordSize V E μ (Fintype.card T) cap := by
  have total := totalWidth_le_records N tile prior payload cap hc
  have h : SeedIntervals.count N bin a ≤ ∑ e, N.width e := by
    rw [SeedIntervals.count_eq_sum]
    exact Finset.sum_le_sum fun e _ => by split <;> omega
  exact (Nat.mul_le_mul_left μ (h.trans total)).trans_lt (wordSize_fits V E μ (Fintype.card T) cap).2.2

/-- The sort width, high congruence input, and actual site data are simultaneously
at most a fixed multiple of log(2nr). `ptr` allows several width-sized pointer
columns to be carried in each physical site's public record. -/
theorem public_word_ranges (I : Type*) [Fintype I] [Nonempty I] (q tags bins nWord ptr : ℕ) (factor : ℕ := 3) :
    ∃ Z : ℕ, ∀ n r V E l w data, 1 ≤ n → 1 ≤ r →
      V+E+Fintype.card (I → Deck l)+1 ≤ r*n →
      w ≤ factor*logWidth r n →
      data ≤ tags+90*q*(l+2*nWord+1)+ptr*w →
      let W := Z*logWidth r n
      l+2*nWord+1 ≤ W ∧ Nat.clog 2 (V+2*E)+w+data+1 ≤ W ∧
        Nat.clog 2 (E+Fintype.card (I → Deck l)*bins)+(Nat.clog 2 bins+keyWidth q l)+w+1 ≤ W := by
  let Z := 20+factor+2*nWord+tags+90*q*(4+2*nWord)+factor*ptr+Nat.clog 2 (bins+1)+Nat.clog 2 bins+360*q
  refine ⟨Z,?_⟩
  intro n r V E l w data hn hr hrows hw hdata W
  let tiles := Fintype.card (I → Deck l)
  let L := logWidth r n
  have hL : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    have hz : 2 ≤ 2*n*r := by nlinarith [Nat.mul_le_mul hn hr]
    exact (Nat.clog_mono_right 2 hz).trans' (by decide)
  have vr : V+E+tiles+1 ≤ 2*n*r := by
    change V+E+tiles+1 ≤ r*n at hrows
    nlinarith
  have index : Nat.clog 2 (V+2*E) ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    apply Nat.clog_mono_right
    change V+E+tiles+1 ≤ r*n at hrows
    nlinarith
  have tileLog : Nat.clog 2 tiles ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact Nat.clog_mono_right 2 (show tiles ≤ 2*n*r by omega)
  have depth := depth_le_clog_tiles I l
  change l ≤ Nat.clog 2 tiles+2 at depth
  have lL : l+1 ≤ 4*L := by omega
  have dn : l+2*nWord+1 ≤ (4+2*nWord)*L := by
    have := Nat.le_mul_of_pos_right (2*nWord) hL
    rw [Nat.add_mul]
    omega
  have dat : data ≤ (tags+90*q*(4+2*nWord)+factor*ptr)*L := by
    have old := Nat.mul_le_mul_left (90*q) dn
    have pointer := Nat.mul_le_mul_left ptr hw
    change w ≤ factor*L at hw
    change ptr*w ≤ ptr*(factor*L) at pointer
    have t := Nat.le_mul_of_pos_right tags hL
    nlinarith only [hdata,old,pointer,t]
  have sortLog : Nat.clog 2 (E+tiles*bins) ≤ Nat.clog 2 (bins+1)+L := by
    apply Nat.clog_le_of_le_pow
    have range : E+tiles*bins ≤ (bins+1)*(2*n*r) := by
      have ht : tiles ≤ 2*n*r := by omega
      nlinarith only [vr,Nat.mul_le_mul_left bins ht]
    rw [pow_add,show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact range.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))
  have kw : keyWidth q l ≤ 360*q*L := by
    change q*(30*(l+1)*3) ≤ _
    nlinarith only [Nat.mul_le_mul_left (90*q) lL]
  have logs := Nat.le_mul_of_pos_right (Nat.clog 2 (bins+1)) hL
  have binLog := Nat.le_mul_of_pos_right (Nat.clog 2 bins) hL
  change w ≤ factor*L at hw
  change _ ≤ Z*L ∧ _ ≤ Z*L ∧ _ ≤ Z*L
  change Nat.clog 2 (E+tiles*bins) ≤ _ at sortLog
  dsimp [Z]
  constructor
  · exact dn.trans (Nat.mul_le_mul_right L (by omega))
  constructor
  · calc
      _ ≤ L+factor*L+(tags+90*q*(4+2*nWord)+factor*ptr)*L+L := by omega
      _ = (tags+90*q*(4+2*nWord)+factor*ptr+factor+2)*L := by ring
      _ ≤ _ := Nat.mul_le_mul_right L (by omega)
  · change Nat.clog 2 (E+tiles*bins)+(Nat.clog 2 bins+keyWidth q l)+w+1 ≤ _
    calc
      _ ≤ (Nat.clog 2 (bins+1)*L+L)+(Nat.clog 2 bins*L+360*q*L)+factor*L+L := by omega
      _ = (Nat.clog 2 (bins+1)+Nat.clog 2 bins+360*q+factor+2)*L := by ring
      _ ≤ _ := Nat.mul_le_mul_right L (by omega)

/-- The same three-address word also holds both successor pointer arrays,
including the seed and band rectangles reserved at this very stage. -/
theorem successorPointers_fit {D m : ℕ} {K : Type*} [Field K] (e : Crossing.PaidIdentity K D m)
    (s : Shape) (V seeds bins r n : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hcap : s.volume V ≤ r*n) (hseeds : seeds ≤ V*bins) (hfixed : sewFactor e bins ≤ n) :
    StaticRows.siteCapacity e s.sites seeds ≤ 2^(3*logWidth r n) ∧
      StaticRows.edgeCapacity e s.edges seeds ≤ 2^(3*logWidth r n) := by
  let U := 2*n*r
  have hU : 1 ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul hn hr]
  have hnu : n ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul_left n hr]
  have hsu : s.volume V ≤ U := hcap.trans (by dsimp [U]; nlinarith)
  have cap : (s.sew e seeds).volume V ≤ U^2 :=
    (Shape.sew_volume e s bins V seeds hseeds).trans ((Nat.mul_le_mul (hfixed.trans hnu) hsu).trans_eq (sq U).symm)
  have cube : U^2 ≤ 2^(3*logWidth r n) := by
    rw [public_logWidth, mul_comm 3 _,pow_mul]
    exact (Nat.pow_le_pow_right hU (by decide : 2 ≤ 3)).trans
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 3)
  have ht := cap.trans cube
  change StaticRows.siteCapacity e s.sites seeds + StaticRows.edgeCapacity e s.edges seeds + V + 1 ≤ _ at ht
  omega

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryNamedState

/-! # Canonical physical state of the shared shortening traversal

At a given node the program can examine only the bits stored by its child
frames. The semantic state therefore retains all of those assigned bits, the
actual sparse row names of its pack, and the accompanying local records.
This makes a motion tie depend on the same concrete arrays in the circuit
and in the tensor history, including values in unused payload positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Packing Shortening Shortening.Adaptive Epoch Physical VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

/-- A placed pack, the actual sparse names used to read it, all assigned public
pins, and the per-node metadata needed for its local site computations. -/
structure NamedState (D : ℕ) (P : Type) (bits : P → ℕ) (K : Type*) (lev V E : ℕ)
    (Pins : Type) (Payload : Type*) where
  /-- Actual layout and field tables at this node. -/
  placed : PlacedPack D P bits K (Cube D) lev
  /-- The stable rows, including the site of each padded cable slot. -/
  names : Directory placed V E
  /-- The entire bit assignment emitted by the shared program. -/
  words : Pins → Bool
  /-- Retained local computation and any further site data. -/
  payload : Payload

namespace NamedState

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {lev V E : ℕ → ℕ} {W : ℕ → Type} {Extra : ℕ → Type*}
    {B : Fin b → Type} [∀ i, Fintype (B i)] [∀ j, Fintype (W j)]
    {w : ℕ → ℕ} (e : PaidIdentity K D m)

/-- An arbitrary level of the named public history. -/
abbrev At (j : ℕ) := NamedState D (Port k P j) (width bits k j) K (lev j) (V j) (E j) (W j) (Extra j)

variable {good : ∀ j, At (D := D) (K := K) (lev := lev) (V := V) (E := E)
    (W := W) (Extra := Extra) (k := k) (bits := bits) j → Prop}

/-- Admissible stored rows. An invariant is imposed only on states used in the physical traversal. -/
abbrev Admissible (good : ∀ j, At (D := D) (K := K) (lev := lev) (V := V) (E := E)
    (W := W) (Extra := Extra) (k := k) (bits := bits) j → Prop) (j : ℕ) := {x // good j x}

variable (stage : ∀ (i : Fin b) (c : Fin k → Admissible good i.val),
    Stage m (B i) (lev (i.val+1)) (fun j => (c j).val.placed))
    (room : ∀ i c a, (stage i c).matched a < 2^w i.val)
    (kernel : Steps k b W (Pin (Cube D) B lev e.count w))
    (names : ∀ i c (hist : (stage i c).Index e),
      Directory ((stage i c).result e hist) (V (i.val+1)) (E (i.val+1)))
    (extra : ∀ i c, (stage i c).Index e → Extra (i.val+1))

/-- Exact input guess assignment of one selected physical histogram. -/
noncomputable def guess (i : Fin b) (c : Fin k → Admissible good i.val) (hist : (stage i c).Index e) :
    Pin (Cube D) B lev e.count w i.val → Bool :=
  (fields (I := Cube D) (B := B) (depth := lev) (e := e) w i).symm
    ((BankCircuit.branches e (stage i c).matched (room i c)).symm hist).val

/-- Evaluate the actual kernel on the child pin assignments, and save the resulting
array together with the physical network and sparse names on that histogram. -/
noncomputable def save (i : Fin b) (c : Fin k → Admissible good i.val) (hist : (stage i c).Index e) :
    At (D := D) (K := K) (lev := lev) (V := V) (E := E) (W := W) (Extra := Extra)
      (k := k) (bits := bits) (i.val+1) :=
  let d := names i c hist
  let x := Sum.elim (fun p : Fin k × W i.val => (c p.1).val.words p.2) (guess e stage room i c hist)
  ⟨((stage i c).result e hist).dense d.cables,d.dense,(kernel i.val i.isLt).eval x ∘ Sum.inl,extra i c hist⟩

/-- The saved pin array is the actual output of this kernel evaluation at the child
arrays and histogram bits. A consumer may read any of its indices, including padding. -/
theorem save_words (i : Fin b) (c : Fin k → Admissible good i.val) (hist : (stage i c).Index e) :
    (save e stage room kernel names extra i c hist).words =
      (kernel i.val i.isLt).eval (Sum.elim (fun p : Fin k × W i.val => (c p.1).val.words p.2)
        (guess e stage room i c hist)) ∘ Sum.inl := rfl

/-- The saved site injection is exactly the site injection computed on this branch. -/
theorem save_sites (i : Fin b) (c : Fin k → Admissible good i.val) (hist : (stage i c).Index e) :
    (save e stage room kernel names extra i c hist).names.sites = (names i c hist).sites := rfl

variable (closed : ∀ i c q, good (i.val+1) (save e stage room kernel names extra i c q))

/-- The admissible normalized program that advances the same assigned words as the circuit.
Its sole closure requirement concerns the exact output just computed at this histogram. -/
noncomputable def program : Normalized.Program (B := B) e
    (fun n (x : Admissible good n) => x.val.placed) where
  stage := stage
  advance i c q := ⟨save e stage room kernel names extra i c q,closed i c q⟩
  sound i c q :=
    let s := (stage i c).result e q
    let d := names i c q
    ⟨s.dense_tensor d.cables,s.dense_length d.cables,s.dense_concentration d.cables⟩

/-- Every actual physical histogram of the named program fits the supplied word widths. -/
theorem fits : (program e stage room kernel names extra closed).Fits w := room

/-- Equality to the actual stored pin vector enforces every payload bit,
including the unspecified entries of the sparse mathematical row relation. -/
def represents : Represents (Admissible good) W := fun _ y x => y = x.val.words

/-- Once the actual occupied reconstruction kernel checks the profile counts on these
named admissible inputs, its successor semantics on the full assigned state is exact by
construction. In particular this does not require deterministic motion selection on any
other representative of the same physical pack. -/
theorem correct (guards : ∀ (i : Fin b) (c : Fin k → Admissible good i.val)
    (g : Pin (Cube D) B lev e.count w i.val → Bool),
    ((kernel i.val i.isLt).eval (Sum.elim (fun p : Fin k × W i.val => (c p.1).val.words p.2) g) (.inr ()) = true
      ↔ BankCircuit.Accepted e (stage i c).matched (fields (e := e) w i g))) :
    let F := program e stage room kernel names extra closed
    LocalCorrect (F.codec (fits e stage room kernel names extra closed)) (represents (good := good)) kernel := by
  let F := program e stage room kernel names extra closed
  let hF : F.Fits w := room
  constructor
  · intro j hj c y g hy
    have he : y = fun a => (c a).val.words := funext hy
    subst y
    exact (guards ⟨j,hj⟩ c g).trans (F.word_image hF ⟨j,hj⟩ c g).symm
  · intro j hj c y g q hy hq
    have he : y = fun a => (c a).val.words := funext hy
    subst y
    subst g
    rfl

end NamedState
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryDenseReconstruction

/-! # Reconstructing the actual sorted physical successor and its saved state

The compiled pass is chosen at the public capacities before the input packs,
moved cable labels, placement, or histogram. Its single flag tests the actual
count tuple. For that tuple its output is a ready occupied segment table of
the physically produced and densely saved successor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Cover.AddressCircuit Crossing Epoch Packing Shortening Catalog StaticRows CombiningStep
open BankCircuit PublicRelative PublicSegments VPVNP.VerifierNetwork ParseBatchSort DirectoryCircuit
open scoped Classical BorderVNP.Epoch.Cube

variable {D m q : ℕ} [NeZero D] {K : Type*} [Field K]
    (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost (Cube D)))

set_option maxHeartbeats 2000000 in
/-- One Boolean frame on the genuinely occupied rows, uniformly over the disjoint
child inputs and the selection of each public profile at those inputs. -/
theorem reconstruct_saved (hm : 0 < m) :
    ∃ C E C' E' G H : ℕ, ∀ {B P : Type} [Fintype B] {bits : P → ℕ}
      (d lev prior copies nSites M nSeeds k w : ℕ), 1 ≤ d → (hl : lev+1 = d+2*pat.depth) →
      let Seed := (Cube D → Deck (lev+1)) × B
      ∀ {σ : Type} [Fintype σ] (pins : PublicPopulation.Pins (Fin M) σ k w) (col : Columns σ M D w)
      (code : Seed ↪ Fin (2^k)) (seed : Seed ≃ Fin nSeeds) (perm : Fin D → Equiv.Perm Seed)
      (guess : Seed → Fin e.count → Fin w → σ) (home : Fin nSites → Fin copies)
      (geo : Frame σ (BatchPorts q pat S d copies nSites nSeeds)),
      nSeeds ≤ 2^w → siteCapacity e nSites nSeeds ≤ 2^w → edgeCapacity e M nSeeds ≤ 2^w →
      let Data := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ f : Frame σ ((Fin (edgeCapacity e M nSeeds) ⊕
          Raw Data (siteCapacity e nSites nSeeds) (edgeCapacity e M nSeeds) w w) ⊕ Unit),
        f.size ≤ geo.size + roundSourceCost (Fintype.card Seed) D M k w C E C' E' e.count
          (PublicPopulation.offsets pins).size (PublicPopulation.frame pins code).size +
          ((1+siteCapacity e nSites nSeeds)*G*(d+1)^H +
            (PublicEndpoints.Successor.cost e M nSeeds w + 3*edgeCapacity e M nSeeds)) ∧
      ∀ (child : Fin copies → PlacedPack D P bits K (Cube D) prior)
        (slot : (raw child).layout.Edge ↪ Fin M) (bin : (raw child).layout.Edge → Option Seed)
        (positive : (raw child).layout.Edge → Bool)
        (g : Placement (m := m) (densePack (raw child) slot) (CutCircuit.denseBin (raw child).layout slot bin)
          perm (Cube D) (SurfaceHost (Cube D) (lev+1))),
        let s : Stage m B lev child := ⟨M,slot,bin,perm,positive,g⟩
        ∀ (old : (raw child).layout.Site ↪ Fin nSites)
          (dummy : Fin (edgeCapacity e M nSeeds) → SiteShape e s.input Seed) (x : σ → Bool),
          Ready e pins col code seed (raw child) bin positive old slot dummy x →
          (f.eval x (.inr ()) = true ↔ Accepted e s.matched (fun a t l => x (guess a t l))) ∧
          ∀ (p : PublicPlacement pat S s.input s.label s.perm lev s.placed),
            PlacementReads s.input s.label s.perm enum pat S home s.placed p old seed.toEmbedding (geo.eval x) →
            ∀ (hist : s.Index e), (∀ a t, (hist a).val t = value (fun j => x (guess a t j))) →
              (s.directory e old seed.toEmbedding dummy hist).dense.Reads (pat.nextSites e S)
                (segmentField enum (pat.nextSites e S) hl) (f.eval x ∘ Sum.inl) := by
  obtain ⟨C,E,C',E',G,H,make⟩ := checked_geometry_frames enum pat e S hm
  refine ⟨C,E,C',E',G,H,?_⟩
  intro B P _ bits d lev prior copies nSites M nSeeds k w hd hl Seed σ _ pins col code seed perm guess home geo hn hs hc Data
  obtain ⟨f,hf,check⟩ := make (A := Seed) (P := Fin copies × P) (bits := fun i => bits i.2) d hd
    copies nSites M nSeeds k w pins col code seed perm guess home geo hn hs hc
  refine ⟨f,hf,?_⟩
  intro child slot bin positive g s old dummy x hx
  obtain ⟨flag,next⟩ := check (raw child) bin positive old slot x dummy hx
  refine ⟨flag,?_⟩
  intro pub reads hist histValue
  have h := next lev hl g pub reads (0,false) hist histValue
  exact Directory.reads_dense _ _ _ ⟨h.1,h.2⟩

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicPackFrontRead

/-! # Reading the calibrated child geometry from its merged public cable records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open PublicSegments PublicParallel Cover Cover.AddressCircuit Epoch PreparedBins Crossing Packing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D n d k V E w : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) {Data : Type*} [Fintype Data] {Port : Type} {bits : Port → ℕ} {K : Type u}
    (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))

/-- A segment reader applied to the saved parallel layout produces a single
set of labels for the actual positive child cables at the motion domain.
Transporting the level changes neither cable charge nor measured distance. -/
theorem frontChildRead (sites : ∀ i, (child i).pack.layout.Site ↪ Fin V)
    (rows : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (field : FieldBit (↥S) (Cube D) (d+2*n+1) → Data)
    (raw : Raw Data (k*V) (k*E) w w → Bool)
    (ready : SegmentReady S (parallelPacks fun i => (child i).pack).layout (parallelName sites)
      (parallelName rows) (parallelDummy dummy) (fun v => (child v.1).site v.2) field
      (fun a => (child a.1).charged a.2) raw)
    (short : ∀ i a, (child i).charged a = true →
      dist ((child i).site ((child i).pack.layout.src a)) ((child i).site ((child i).pack.layout.dst a)) ≤ 2*h)
    (reader : Frame (Raw Data (k*V) (k*E) w w) (Classified Data (↥B.types) (k*V) (k*E) w w))
    (recovers : Reconstructs.{_,u} B (factorEnum D) (by omega)
      (fieldAtLevel (Nat.add_right_comm d (2*n) 1) field) reader) :
    ∃ L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child),
      PhysicalReads B (factorEnum D) (by omega) (fieldAtLevel (Nat.add_right_comm d (2*n) 1) field)
        (fun i => (child i).pack) (fun i => (child i).active) (childSites child) L (parallelName rows) (reader.eval raw) := by
  let level := Nat.add_right_comm d (2*n) 1
  obtain ⟨valid,fieldRead⟩ := ready.fields_atLevel level
  have hdist (i a) (ha : (child i).charged a = true) :
      dist (childSites child i ((child i).pack.layout.src a)) (childSites child i ((child i).pack.layout.dst a)) ≤ 2*h := by
    rw [childSites,childSites,levelCast_dist]
    exact short i a ha
  have out := recovers (fun i => (child i).pack) (childSites child) (fun i v => valid ⟨i,v⟩)
    (fun i => (child i).charged) (parallelName sites) (parallelName rows) (parallelDummy dummy)
    raw ready.names fieldRead ready.charge hdist
  rw [positiveMask_childSites child] at out
  exact out

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryBoundaryPoints

/-! # Translating a fixed finite geodesic catalog on public deck coordinates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.Catalog Shortening.PublicRelative Crossing Cover Cover.AddressCircuit Epoch
open StackFrame RationalHitting
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

private theorem productMul_frames :
    ∃ C e : ℕ, ∀ q l, ∃ f : Frame (ProductSlots q l ⊕ ProductSlots q l) (ProductSlots q l),
      f.size ≤ 1 + q*C*(l+1)^e ∧ ∀ a b : Fin q → Deck l,
        f.eval (Sum.elim (productWires l a) (productWires l b)) = productWires l (a*b) := by
  obtain ⟨C,e,hm⟩ := deckMul_frames
  refine ⟨C,e,?_⟩
  intro q l
  obtain ⟨f,hf,ev⟩ := hm l
  let wires (i : Fin q) : Slots (width l) ⊕ Slots (width l) → ProductSlots q l ⊕ ProductSlots q l :=
    Sum.elim (fun j => .inl (i,j)) (fun j => .inr (i,j))
  let row (i : Fin q) := f.subst (Frame.initial (wires i))
  obtain ⟨out,hs,he⟩ := exists_parallelFrames (out := fun _ : Fin q => Slots (width l)) row
  refine ⟨out.select (fun j : ProductSlots q l => ⟨j.1,j.2⟩),?_,?_⟩
  · simpa [row,Nat.mul_assoc] using hs.trans (Nat.add_le_add_left (Finset.sum_le_sum
      (fun (i : Fin q) _ => show (row i).size ≤ C*(l+1)^e by simpa [row] using hf)) 1)
  · intro a b
    let x := Sum.elim (productWires l a) (productWires l b)
    have hw (i : Fin q) : (Frame.initial (wires i)).eval x = Sum.elim (deckWires l (a i)) (deckWires l (b i)) := by
      funext j
      cases j <;> simp [wires,x,productWires]
    funext j
    rw [Frame.select_eval]
    change out.eval x ⟨j.1,j.2⟩ = _
    rw [he]
    exact (Frame.subst_eval f (Frame.initial (wires j.1)) x j.2).trans
      (by rw [hw,ev]; rfl)

variable {I M : Type*} [Fintype I] [Fintype M] {q : ℕ} (enum : Fin q ≃ I)

/-- A single lookup of a relative template provides its canonical chart index and its
tile carry. Right multiplication by that carry gives the true tile of the translated
point, including boundary points. The polynomial bound is uniform over the point table. -/
theorem translatedPoint_frames (S : Finset (HyperbolicHost I)) :
    ∃ C e : ℕ, ∀ (d : ℕ) (point : M → HyperbolicHost I),
      ∃ f : Frame (M ⊕ ProductSlots q (d+1)) (ProductSlots q (d+1) ⊕ ↥S),
        f.size ≤ C*(d+2)^e ∧ ∀ m (a : I → gamma 1),
          f.eval (Sum.elim (fun s => decide (s=m)) (productWires _ (fun i => (a (enum i) : Deck (d+1))))) =
            quotientRow enum S d rfl (productProjection (d+1) (translatePoint a (point m))) := by
  obtain ⟨U,u,hm⟩ := productMul_frames
  let B : TimeBound := 1 + .const (q*U)*TimeBound.variable^u +
    .const (Fintype.card M*(3*Fintype.card M+2)) +
    (.const (90*q)*TimeBound.variable + .const (Fintype.card ↥S)) * .const (2*Fintype.card M+1)
  obtain ⟨C,e,_,_,hb⟩ := B.growth
  refine ⟨C,e,?_⟩
  intro d point
  let l := d+1
  let one (m : M) := fun t => decide (t=m)
  have hinj : Function.Injective one := by
    intro a b h
    have h' := congrFun h a
    simpa [one] using h'
  let tab (m : M) : ProductSlots q l ⊕ ↥S → Bool := Sum.elim
    (productWires l (fun i => productAddress d (productProjection (d+1) (point m)) (enum i)))
    (fun t => decide (t.val=normalize (point m)))
  obtain ⟨table,ht,et⟩ := lookupFrame one hinj tab
  obtain ⟨mul,hs,em⟩ := hm q l
  let source := (table.subst (Frame.initial (Sum.inl : M → M ⊕ ProductSlots q l))).withInput
  let pair : ProductSlots q l ⊕ ProductSlots q l → (M ⊕ ProductSlots q l) ⊕ (ProductSlots q l ⊕ ↥S) :=
    Sum.elim (fun i => .inl (.inr i)) (fun i => .inr (.inl i))
  let suffix := parallelFrame (mul.subst (Frame.initial pair)) (Frame.initial (fun i : ↥S => .inr (.inr i)))
  refine ⟨suffix.subst source,?_,?_⟩
  · have hc : Fintype.card (ProductSlots q l ⊕ ↥S) = 90*q*(d+2)+Fintype.card ↥S := by
      simp [ProductSlots,Slots,OAI.Computability.BorderVNP.Cover.AddressCircuit.width,l]; ring
    rw [hc] at ht
    have hsize : (suffix.subst source).size = table.size + mul.size := by simp [suffix,source]
    rw [hsize]
    have h := hb (d+2) (by omega)
    simp only [B,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,TimeBound.eval_variable,
      TimeBound.eval_const,TimeBound.eval_numeral] at h
    change mul.size ≤ 1 + q*U*(d+2)^u at hs
    omega
  · intro m a
    let x := Sum.elim (one m) (productWires l (fun i => (a (enum i) : Deck l)))
    have ht : (table.subst (Frame.initial (Sum.inl : M → M ⊕ ProductSlots q l))).eval x = tab m := by
      have hi : (Frame.initial (Sum.inl : M → M ⊕ ProductSlots q l)).eval x = one m := funext fun _ => by simp [x]
      funext j
      rw [Frame.subst_eval,hi,et]
    have hp : (Frame.initial pair).eval (source.eval x) = Sum.elim
        (productWires l (fun i => (a (enum i) : Deck l)))
        (productWires l (fun i => productAddress d (productProjection (d+1) (point m)) (enum i))) := by
      funext j
      cases j with
      | inl j => simp [pair,source,x]
      | inr j => simp only [pair,Frame.initial_eval,Sum.elim_inr,source,Frame.withInput_eval_inr,ht,tab,Sum.elim_inl]
    funext j
    cases j with
    | inl j =>
      change (suffix.subst source).eval x (.inl j) = _
      simp only [Frame.subst_eval,suffix,parallelFrame_eval_inl,hp,em,quotientRow,Sum.elim_inl,
        productAddress_translate]
      rfl
    | inr j =>
      change (suffix.subst source).eval x (.inr j) = _
      rw [Frame.subst_eval]
      simp only [suffix,parallelFrame_eval_inr,Frame.initial_eval,source,Frame.withInput_eval_inr,ht,
        tab,Sum.elim_inr,quotientRow,relative_projection,normalize_translate]

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistorySubdivisionPointers

/-! # Stable cable, width, and pointer words for a subdivided public row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Crossing Cover Cover.AddressCircuit Epoch
open ParseBatchSort BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Row-major hop ID in the stripe reserved for each old edge. -/
def edgeIndex (E extra : ℕ) : Fin E × Fin (extra+1) ≃ Fin ((extra+1)*E) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm E (extra+1)))

/-- Public fields of one reserved subdivision cable. The two flag bits are
occupancy (true) and the geodesic charge (false). -/
abbrev CableBit (w : ℕ) := Bool ⊕ (Fin w ⊕ Bool × Fin w)

/-- A cable endpoint is an old dynamic pointer or a new static equality-site ID. -/
inductive Pointer
  | old (source : Bool)
  | equality (id : ℕ)

/-- The ordered endpoints of a charged hop, retained frozen wire, or unused stripe.
Unused slots point at the original source at both ends. -/
def pointer (V extra e j : ℕ) (active source : Bool) : Pointer :=
  if active then
    if source then
      if j=0 then .old true else .equality (V+extra*e+(j-1))
    else
      if j=extra then .old false else .equality (V+extra*e+j)
  else .old (if j=0 then source else true)

variable {M : Type*} [Fintype M] {q l V E w extra : ℕ}
private abbrev X := Pins M q l V E w

private def ptrExpr (e : Fin E) (j : Fin w) : Pointer → Expr (X (M := M) (q := q) (l := l) (V := V) (E := E) (w := w))
  | .old side => .input (.inr (.inr (.inr (e,.inr (side,j)))))
  | .equality n => .const (n.testBit (w-1-j.val))

private def bitExpr (e : Fin E) (j : Fin (extra+1)) :
    CableBit w → Expr (Pins M q l V E w) :=
  let active : Expr _ := .input (.inr (.inl e))
  let width (bit : Fin w) : Expr _ := .input (.inr (.inr (.inr (e,.inl bit))))
  fun field => match field with
    | .inl true => if j.val=0 then .input (.inl (e,.inl ())) else active
    | .inl false => active
    | .inr (.inl bit) => if j.val=0 then width bit else .and active (width bit)
    | .inr (.inr (side,bit)) => mux active (ptrExpr e bit (pointer V extra e.val j.val true side))
      (ptrExpr e bit (pointer V extra e.val j.val false side))

/-- Parallel Boolean writer for all cable fields of the next sparse layout. -/
noncomputable def cableFrame (M : Type*) [Fintype M] (q l V E w extra : ℕ) :
    Frame (Pins M q l V E w) (Fin ((extra+1)*E) × CableBit w) :=
  (Frame.initial id).step (fun a => bitExpr ((edgeIndex E extra).symm a.1).1 ((edgeIndex E extra).symm a.1).2 a.2)

omit [Fintype M] in
private theorem ptr_size (e : Fin E) (j : Fin w) (p : Pointer) :
    (ptrExpr (M := M) (q := q) (l := l) (V := V) e j p).size = 1 := by cases p <;> rfl

/-- Constant gates per bit suffice: the equality-site ID is a static literal. -/
theorem cableFrame_size (M : Type*) [Fintype M] (q l V E w extra : ℕ) :
    (cableFrame M q l V E w extra).size ≤ (extra+1)*E*(2+3*w)*8 := by
  have h (e : Fin E) (j : Fin (extra+1)) (b : CableBit w) :
      (bitExpr (M := M) (q := q) (l := l) (V := V) e j b).size ≤ 8 := by
    rcases b with (b | b | ⟨side,bit⟩)
    · cases b <;> simp [bitExpr,Expr.size]
      split <;> simp [Expr.size]
    · simp only [bitExpr]; split <;> simp [Expr.size]
    · simp [bitExpr,mux,Expr.size,ptr_size]
  have b := Frame.step_size_le (Frame.initial (id : Pins M q l V E w → _))
    (fun a : Fin ((extra+1)*E) × CableBit w => bitExpr ((edgeIndex E extra).symm a.1).1 ((edgeIndex E extra).symm a.1).2 a.2)
    8 (fun a => h _ _ _)
  simpa [cableFrame,CableBit,Nat.mul_comm 8,show w + 2*w=3*w by omega] using b

/-- Evaluate one pointer from the stored old address or its fixed new ID. -/
def Pointer.value (x : Pins M q l V E w → Bool) (e : Fin E) : Pointer → ℕ
  | .old side => Shortening.PublicEndpoints.address (fun j => x (.inr (.inr j))) e side
  | .equality n => n % (2^w)

private theorem bit_eval (x : Pins M q l V E w → Bool) (e : Fin E) (j : Fin (extra+1)) (b : CableBit w) :
    (cableFrame M q l V E w extra).eval x (edgeIndex E extra (e,j),b) = (bitExpr e j b).eval x := by
  have hx : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
  simp [cableFrame,hx]

theorem cableFrame_present (x : Pins M q l V E w → Bool) (e : Fin E) (j : Fin (extra+1)) :
    (cableFrame M q l V E w extra).eval x (edgeIndex E extra (e,j),.inl true) =
      if j.val=0 then x (.inl (e,.inl ())) else x (.inr (.inl e)) := by rw [bit_eval]; simp [bitExpr]; split <;> rfl

theorem cableFrame_charge (x : Pins M q l V E w → Bool) (e : Fin E) (j : Fin (extra+1)) :
    (cableFrame M q l V E w extra).eval x (edgeIndex E extra (e,j),.inl false) = x (.inr (.inl e)) := by
  rw [bit_eval]; rfl

theorem cableFrame_width (x : Pins M q l V E w → Bool) (e : Fin E) (j : Fin (extra+1)) :
    value (fun b => (cableFrame M q l V E w extra).eval x (edgeIndex E extra (e,j),.inr (.inl b))) =
      if j.val=0 ∨ x (.inr (.inl e))=true then value (fun b => x (.inr (.inr (.inr (e,.inl b))))) else 0 := by
  simp_rw [bit_eval]
  by_cases hj : j.val=0
  · simp [bitExpr,hj,Expr.eval]
  · have hz : value (fun _ : Fin w => false) = 0 := by
      induction w with
      | zero => rfl
      | succ k ih => simpa [value] using ih
    cases he : x (.inr (.inl e)) <;> simp [bitExpr,hj,he,Expr.eval,hz]

theorem cableFrame_pointer (x : Pins M q l V E w → Bool) (e : Fin E) (j : Fin (extra+1)) (side : Bool) :
    value (fun b => (cableFrame M q l V E w extra).eval x (edgeIndex E extra (e,j),.inr (.inr (side,b)))) =
      (pointer V extra e.val j.val (x (.inr (.inl e))) side).value x e := by
  have hp (p : Pointer) : value (fun b => (ptrExpr e b p).eval x) = p.value x e := by
    cases p with
    | old side => rfl
    | equality n => exact ParseRecords.bigValue_testBit w n
  simp_rw [bit_eval,bitExpr,mux_eval,Expr.eval]
  by_cases he : x (.inr (.inl e)) = true
  · simp [he,hp]
  · have hf := Bool.eq_false_iff.mpr he
    simp [hf,hp]

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalCandidate

/-!
# Stable route rows for a candidate terminal motion

One parallel bank moves the physical sites. A sparse join retrieves the two
moved addresses at every cable. The resulting tests determine its new charge
and canonical move. Site numbers, port attachments, widths and occupied
zero-width cables continue to have their original public names.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Shortening Epoch Catalog PublicRelative PublicSegments PublicEndpoints Crossing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Terminal input columns in the public history circuit's ordinary wire order. -/
abbrev Input (Data : Type*) (V E w : ℕ) := Fin E ⊕ Raw Data V E w w

variable {D q lev V E w a : ℕ} {Data P : Type} [Fintype Data] {R : Type*} {bits : P → ℕ}
  (enum : Fin q ≃ Cube D) (S : Finset (HyperbolicHost (Cube D)))

/-- The relative tag and product address are read from the shared geometry column. -/
private def fromField {l : ℕ} (hl : lev+1=l) :
    ↥S ⊕ ProductSlots q l → FieldBit (↥S) (Cube D) (lev+1) :=
  Sum.elim Sum.inl (fun j => .inr (enum j.1, cast (congrArg (fun n => StackFrame.Slots (width n)) hl.symm) j.2))

private theorem fromField_projection {l : ℕ} (hl : lev+1=l) (u : HyperbolicHost (Cube D))
    (h : relative lev (productProjection (lev+1) u) ∈ S) :
    siteBits (productProjection (lev+1) u) h ∘ fromField enum S hl = liftRow enum S l u h := by
  subst l
  funext j
  cases j <;> rfl

private theorem projection_cast {I : Type} {n l : ℕ} (h : n=l) (u : HyperbolicHost I) :
    levelCast h (productProjection n u) = productProjection l u := by cases h; rfl

variable {d : ℕ} (hl : lev+1=d+2+2*a)
  (field : FieldBit (↥S) (Cube D) (lev+1) → Data) {g : Cube D → Cover.Frame.SL}
  (hg : ∀ i, Cover.Frame.Clears (g i) a)

/-- The moved quotient address used by the terminal width objective. -/
noncomputable def addressAfter (v : SurfaceHost (Cube D) (lev+1)) : Cube D → Deck (d+2) :=
  productAddress (d+1) (productMotion (d+2) (Equiv.refl _) hg (levelCast hl v))

variable {p : PlacedPack D P bits R (Cube D) lev} (dir : Normalized.Directory p V E)

/-- Exact low coordinates on each occupied site in its original row. -/
theorem movedSiteBank (one : Frame (↥S ⊕ ProductSlots q (d+2+2*a)) (ProductSlots q (d+2)))
    (ho : MovesSite enum S (g := g) (d+2) one) :
    ∃ f : Frame (Input Data V E w) (Fin V × ProductSlots q (d+2)), f.size ≤ 1+V*one.size ∧
      ∀ {P : Type} {R : Type*} {bits : P → ℕ} {p : PlacedPack D P bits R (Cube D) lev}
        (dir : Normalized.Directory p V E) (x : Input Data V E w → Bool), dir.Reads S field x →
        ∀ v j, f.eval x (dir.sites v,j) = productWires (d+2) (addressAfter hl hg (p.site v) ∘ enum) j := by
  let pin (i : Fin V) j : Input Data V E w := .inr (.inr (.inl (i,field (fromField enum S hl j))))
  let lane i := one.subst (Frame.initial (pin i))
  obtain ⟨bank,hb,he⟩ := exists_parallelFrames (out := fun _ : Fin V => ProductSlots q (d+2)) lane
  refine ⟨bank.select (fun j => ⟨j.1,j.2⟩),?_,?_⟩
  · simpa [lane] using hb
  · intro P R bits p dir x h v j
    obtain ⟨u,hu⟩ := Framed.exists_site_lift (lev+1) (p.site v)
    have hc := h.geometry.valid v
    rw [← hu] at hc
    have hr : (Frame.initial (pin (dir.sites v))).eval x = liftRow enum S (d+2+2*a) u hc := by
      rw [← fromField_projection enum S hl u hc]
      funext t
      rw [Frame.initial_eval]
      change x (.inr (.inr (.inl (dir.sites v,field (fromField enum S hl t))))) = _
      have hz := h.geometry.payload v (fromField enum S hl t)
      simpa only [Function.comp_apply,← hu] using hz
    rw [Frame.select_eval,he,show lane (dir.sites v) = one.subst (Frame.initial (pin (dir.sites v))) from rfl,
      Frame.subst_eval,hr,ho u hc]
    rw [addressAfter,← hu,projection_cast]; rfl

/-- Exact wires of a full candidate, prior to the global comparison of scores. -/
structure CandidateRows (L : ℝ) (y : RouteRows.Pins (allowedMoves (Cube D) L) q (d+2) V E w → Bool) : Prop where
  /-- The same stored addresses and widths, including holes. -/
  names : PublicEndpoints.Represents p.pack.layout dir.sites dir.cables dir.dummy (fun j => y (.inr (.inr j)))
  /-- Candidate tile coordinates at every physical vertex. -/
  origins : ∀ v j, y (.inr (.inr (.inl (dir.sites v,j)))) =
    productWires (d+2) (addressAfter hl hg (p.site v) ∘ enum) j
  /-- Stable occupancy of all physical cable names. -/
  present : ∀ i, y (.inl (i,.inl ())) = true ↔ i ∈ Set.range dir.cables
  /-- Charge mask after the endpoint test. -/
  active : ∀ e, y (.inr (.inl (dir.cables e))) = (p.charged e && decide
    (addressAfter hl hg (p.site (p.pack.layout.src e)) ≠ addressAfter hl hg (p.site (p.pack.layout.dst e))))
  /-- Padding is never charged. -/
  hole : ∀ i, i ∉ Set.range dir.cables → y (.inr (.inl i)) = false
  /-- Move selection agrees with the exact product group equality and fixed list order. -/
  moves : ∀ e t, let src := addressAfter hl hg (p.site (p.pack.layout.src e))
                 let dst := addressAfter hl hg (p.site (p.pack.layout.dst e))
                 y (.inl (dir.cables e,.inr t)) = true ↔
                   dst = src * reduceMove (d+1) t.val ∧
                     ∀ j ∈ SiteRoutes.alignedIndices L (d+1) src dst, Fintype.equivFin _ t ≤ j

set_option maxHeartbeats 1800000 in
/-- One sparse join of the candidate's moved site coordinates handles all
endpoint queries. Its two remaining gate terms are one site frame per site
and one move test per cable. -/
theorem candidate_frames (L : ℝ) (fit : V ≤ 2^w)
    (one : Frame (↥S ⊕ ProductSlots q (d+2+2*a)) (ProductSlots q (d+2)))
    (ho : MovesSite enum S (g := g) (d+2) one)
    (move : Frame (CableIn q (d+2)) (Unit ⊕ ↥(allowedMoves (Cube D) L)))
    (hm : MoveSemantics enum L (d+1) move) :
    ∃ f : Frame (Input Data V E w) (RouteRows.Pins (allowedMoves (Cube D) L) q (d+2) V E w),
      f.size ≤ (1+V*one.size) + 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+Fintype.card (ProductSlots q (d+2))+1)^3 +
        (1+E*move.size) ∧
      ∀ {P : Type} {R : Type*} {bits : P → ℕ} {p : PlacedPack D P bits R (Cube D) lev}
        (dir : Normalized.Directory p V E) (x : Input Data V E w → Bool), dir.Reads S field x →
        CandidateRows enum hl hg dir L (f.eval x) := by
  let T := ProductSlots q (d+2)
  let X := Input Data V E w
  obtain ⟨sites,hsites,horigin⟩ := movedSiteBank (V := V) (E := E) (w := w) enum S hl field hg one ho
  let old := Frame.initial (fun j : Fin E × (Fin w ⊕ Bool × Fin w) => (.inr (.inr (.inr j)) : X))
  let place := parallelFrame sites old
  let join := PublicEndpoints.join T w fit (cables := E)
  let both := (join.subst place).withInput
  let Aug := X ⊕ PublicEndpoints.Outputs T V E w w
  let read (e : Fin E) : CableIn q (d+2) → Aug :=
    Sum.elim (fun _ => .inl (.inr (.inl e))) (fun j => .inr (.inr ((e,j.1),j.2)))
  let lane (i : Fin E) := move.subst (Frame.initial (read i))
  obtain ⟨bank,hbank,heval⟩ := exists_parallelFrames (out := fun _ : Fin E => Unit ⊕ ↥(allowedMoves (Cube D) L)) lane
  let pin : RouteRows.Pins (allowedMoves (Cube D) L) q (d+2) V E w → Aug ⊕ (Σ _ : Fin E, Unit ⊕ ↥(allowedMoves (Cube D) L)) :=
    Sum.elim (fun j => j.2.elim (fun _ => .inl (.inl (.inl j.1))) (fun t => .inr ⟨j.1,.inr t⟩))
      (Sum.elim (fun e => .inr ⟨e,.inl ()⟩) (fun j => .inl (.inr (.inl j))))
  let f := (bank.withInput.subst both).select pin
  refine ⟨f,?_,?_⟩
  · have hj := PublicEndpoints.join_size (cables := E) T w fit
    have hb : bank.size ≤ 1+E*move.size := by simpa [lane] using hbank
    have htotal : f.size = (sites.size+join.size)+bank.size := by
      change (bank.withInput.subst both).size = _
      rw [Frame.subst_size]
      change (join.subst place).size+bank.size = _
      rw [Frame.subst_size]
      change (parallelFrame sites old).size+join.size+bank.size = _
      rw [parallelFrame_size,show old.size = 0 from rfl,add_zero]
    rw [htotal]
    exact Nat.add_le_add (Nat.add_le_add hsites hj) hb
  · intro P R bits p dir x hx
    have names : PublicEndpoints.Represents p.pack.layout dir.sites dir.cables dir.dummy (place.eval x) := by
      constructor
      · intro i side
        simpa [address,place,old] using hx.geometry.names.addresses i side
      · intro i
        simpa [place,old] using hx.geometry.names.widths i
    have copied (j : PublicEndpoints.Inputs T V E w w) : f.eval x (.inr (.inr j)) = place.eval x j := by
      simp only [f,pin,Frame.select_eval,Sum.elim_inr,Frame.subst_eval,Frame.withInput_eval_inl]
      change (join.subst place).withInput.eval x (.inr (.inl j)) = _
      rw [Frame.withInput_eval_inr,Frame.subst_eval]
      exact join_input fit _ _
    have org (v : p.pack.layout.Site) (j : T) : place.eval x (.inl (dir.sites v,j)) =
        productWires (d+2) (addressAfter hl hg (p.site v) ∘ enum) j := by
      rw [show place = parallelFrame sites old from rfl,parallelFrame_eval_inl]
      exact horigin dir x hx v j
    have present (i : Fin E) : f.eval x (.inl (i,.inl ())) = x (.inl i) := by
      simp only [f,pin,Frame.select_eval,Sum.elim_inl,Frame.subst_eval,Frame.withInput_eval_inl]
      exact Frame.withInput_eval_inl _ _ _
    have test (i : Fin E) (j : Unit ⊕ ↥(allowedMoves (Cube D) L)) :
        f.eval x (j.elim (fun _ => .inr (.inl i)) (fun t => .inl (i,.inr t))) =
          move.eval ((Frame.initial (read i)).eval (both.eval x)) j := by
      cases j with
      | inl u => cases u; simp [f,pin,Frame.subst_eval,heval,lane]
      | inr t => simp [f,pin,Frame.subst_eval,heval,lane]
    have read_pair (i : Fin E) (v u : p.pack.layout.Site) (z : ℕ)
        (hj : JoinedRow fit (place.eval x) i (dir.sites v) (dir.sites u) z) :
        (Frame.initial (read i)).eval (both.eval x) = cableInput (x (.inr (.inl i)))
          (addressAfter hl hg (p.site v) ∘ enum) (addressAfter hl hg (p.site u) ∘ enum) := by
      funext j
      rcases j with t | ⟨b,j⟩
      · simp [read,both,cableInput]
      · cases b
        · simp only [Frame.initial_eval,read,Sum.elim_inr,both,Frame.withInput_eval_inr,Frame.subst_eval]
          exact (hj.2.1 j).trans (org u j)
        · simp only [Frame.initial_eval,read,Sum.elim_inr,both,Frame.withInput_eval_inr,Frame.subst_eval]
          exact (hj.1 j).trans (org v j)
    have pair (e : p.pack.layout.Edge) := read_pair (dir.cables e) (p.pack.layout.src e) (p.pack.layout.dst e)
      (p.pack.layout.width e) (join_occupied p.pack.layout dir.sites dir.cables dir.dummy fit names e)
    refine ⟨?_,fun v j => (copied _).trans (org v j),fun i => (present i).symm ▸ hx.present i,?_,?_,?_⟩
    · have h := funext copied
      exact h.symm ▸ names
    · intro e
      apply (test (dir.cables e) (.inl ())).trans
      rw [pair,hm.charge]
      exact congrArg (fun b => b && _) (hx.geometry.charge e)
    · intro i hi
      let v := dir.dummy (Packing.Names.rowSlot i)
      have h := read_pair i v v 0 (join_unused p.pack.layout dir.sites dir.cables dir.dummy fit names i hi)
      apply (test i (.inl ())).trans
      rw [h,hm.charge]
      simp
    · intro e t
      have ht := test (dir.cables e) (.inr t)
      change f.eval x (.inl (dir.cables e,.inr t)) = _ at ht
      rw [ht,pair]
      exact hm.first _ _ _ _

end PackedHistoryCircuit.Terminal

end BorderVNP
end Computability
end OAI

end
