module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0214
public import OAI.Computability.BorderVNP.PlaneProof.S0115
public import OAI.Computability.BorderVNP.PlaneProof.S0097
public import OAI.Computability.BorderVNP.PlaneProof.S0238
public import OAI.Computability.BorderVNP.PlaneProof.S0242
public import OAI.Computability.BorderVNP.PlaneProof.S0236
public import OAI.Computability.BorderVNP.PlaneProof.S0237
public import OAI.Computability.BorderVNP.PlaneProof.S0241
public import OAI.Computability.BorderVNP.PlaneProof.S0197
public import OAI.Computability.BorderVNP.PlaneProof.S0163
public import OAI.Computability.BorderVNP.PlaneProof.S0151
public import OAI.Computability.BorderVNP.PlaneProof.S0243
public import OAI.Computability.BorderVNP.PlaneProof.S0177
public import OAI.Computability.BorderVNP.PlaneProof.S0232

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPacketTallyBounds

/-! # Counting all scalar occurrences on an assigned packet path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries
open scoped BigOperators Classical

set_option synthInstance.maxSize 1000

variable {n d blocks b h K s D B : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    [Fintype Cell] [DecidableEq Cell] {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
    {N : Network D P bits} {cell : N.Site → Cell}
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry Param Gadget))
    (x : Ports bits) (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (words : PowerWords Team Param Gadget B N tags) (label : Cell → Label (n+1) d)
    (team : Fin d → Team)

omit [Fintype Cell] [DecidableEq Cell] [Fintype Param] in
/-- On any actual path, a cube vertex selects exactly one local table
position. The public owner of this vertex can depend on the entire selector. -/
theorem pathExtra_count_le_one (a : Path N cell n d blocks b h K s)
    (v : Packet n d blocks × Vertex (n+1)) (g : Gadget) :
    (counters (pathExtra (Param := Param) pos a v)).2 g ≤ 1 := by
  let selected := pos v.1 (Cube.Tally.packetEntry D b s (a.2.2.2.1 v.1) v.2 (a.2.2.1 v.1) (a.2.2.2.2 v.1))
  change (Finsupp.single selected (1:ℕ)) g ≤ 1
  classical
  by_cases h : selected = g <;> simp [h]

omit [Fintype Cell] in
/-- Every global scalar multiplicity fits the total expanded host payload
plus one table use for each packet vertex, independent of owner and field. -/
theorem pathTally_count_le {payload : N.Site → ℕ} (ht : PayloadBound tags payload)
    (a : Path N cell n d blocks b h K s) (g : Gadget) :
    (∑ t, (pathTally slot tags x pos words label team a).counts t g) ≤
      (∑ v, payload v) + Fintype.card (Packet n d blocks × Vertex (n+1)) :=
  words.counts_le_payload (pathEdges slot a) (fun _ p => x p.val) (pathExtra pos a)
    (pathOwner label team a) ht (pathExtra_count_le_one pos a) g

end Cube.Physical

namespace Diagonal.Tally

open scoped BigOperators Classical

/-- Numbering teams and parameter labels for the entry reader preserves each
scalar's exact total multiplicity. -/
theorem sum_renumber_counts {T U P Q G : Type*} [Fintype T] [Fintype U]
    {b : ℕ} (teams : T ≃ U) (params : P ≃ Q) (t : Tally T P G b) (g : G) :
    (∑ u, (t.renumber teams params).counts u g) = ∑ v, t.counts v g :=
  Fintype.sum_equiv teams.symm _ _ (fun _ => rfl)

end Diagonal.Tally

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicSegmentHistogram

/-!
# The exact moved histogram from the named geometric network

One public circuit reads the stable source/destination identifiers, recovers
actual shortest oriented types, applies the selected common whole-pack motions,
and returns the integer allocator population at every legal geometric seed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.Frame Cover.AddressCircuit Epoch Catalog Crossing Packing PreparedBins PackMotions
open PublicPopulation Hecke
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n copies V E k w : ℕ} {Data M : Type*} [Fintype Data] [Fintype M] [DecidableEq M]
variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable (enum : Fin q ≃ Cube D) (perm : M → Equiv.Perm (Cube D))
variable (word : M → ProductSample (lattice 1) elliptic (Cube D) n)

private noncomputable def withMotion {l : ℕ}
    (g : Frame (Raw Data V E k w) (Classified Data (↥B.types) V E k w)) :
    Frame (Motion M q l copies ⊕ Raw Data V E k w)
      (Motion M q l copies ⊕ Classified Data (↥B.types) V E k w) :=
  parallelFrame (Frame.initial Sum.inl) (g.subst (Frame.initial Sum.inr))

omit [DecidableEq M] in
private theorem withMotion_eval {l : ℕ} (g : Frame (Raw Data V E k w) (Classified Data (↥B.types) V E k w))
    (b : Motion M q l copies → Bool) (x : Raw Data V E k w → Bool) :
    (withMotion B g).eval (Sum.elim b x) = Sum.elim b (g.eval x) := by
  have get : (Frame.initial (Sum.inr : Raw Data V E k w → Motion M q l copies ⊕ Raw Data V E k w)).eval
      (Sum.elim b x) = x := funext fun _ => by simp
  funext j
  cases j <;> simp [withMotion,Frame.subst_eval,get]

/-- Physical meaning of the live fields, moved bin addresses and bin counts
emitted by a stage. The joint lifts are chosen before the pack motion bank. -/
def HistogramRows {d : ℕ} (hd : 1 ≤ d)
    (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data) (home : Fin E → Fin copies)
    (f : Frame (Motion M q (d+2*n) copies ⊕ Raw Data V E k w)
      (Classified Data (↥B.types) V E k w ⊕
        ((Fin E × (ProductSlots q (d+2*n) ⊕ B.Bin)) ⊕ (((Cube D → Deck (d+2*n)) × B.Bin) × Fin w)))) : Prop :=
  ∀ {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (valid : ∀ i v, relativeAt _ (by omega) (sites i v) ∈ S)
    (charged : ∀ i, (input i).layout.Edge → Bool)
    (site : (parallelPacks input).layout.Site ↪ Fin V) (rows : (parallelPacks input).layout.Edge ↪ Fin E)
    (dummy : Fin E → (parallelPacks input).layout.Site) (x : Raw Data V E k w → Bool),
    (∀ e, home (rows e) = e.1) →
    PublicEndpoints.Represents (parallelPacks input).layout site rows dummy (x ∘ Sum.inr) →
    (∀ (v : (parallelPacks input).layout.Site) j, x (.inr (.inl (site v,field j))) =
      siteAtBits (by omega) (sites v.1 v.2) (valid _ _) j) →
    (∀ e : (parallelPacks input).layout.Edge, x (.inl (rows e)) = charged e.1 e.2) →
    (∀ i e, charged i e = true → dist (sites i ((input i).layout.src e))
      (sites i ((input i).layout.dst e)) ≤ 2*h) →
    let active := positiveMask input sites charged
    ∃ L : Labels B input active sites, ∀ (pick : Fin copies → M)
      (shift : Fin copies → Cube D → Deck (d+2*n)),
      let bin := jointTags B perm word input active sites L pick shift
      let run := f.eval (Sum.elim (motionWires enum pick shift) x)
      PhysicalReads B enum (by omega) field input active sites L rows (run ∘ Sum.inl) ∧
      (∀ cable : Active input active, ∃ v, bin ⟨cable.1,cable.2.val⟩ = some v ∧
        ∀ j, run (.inr (.inl (rows ⟨cable.1,cable.2.val⟩,j))) = PublicMovedBin.binWires B enum v j) ∧
      ((∀ z, SeedIntervals.count (parallelPacks input).layout bin z < 2^w) → ∀ z,
        ParseBatchSort.value (fun j => run (.inr (.inr (z,j)))) =
          SeedIntervals.count (parallelPacks input).layout bin z)

set_option maxHeartbeats 1200000 in
/-- Exact aggregate of selected bins, starting with the two actual endpoint IDs
and the site table rather than precomputed cable labels or bin populations. -/
theorem rawHistogram_frames :
    ∃ cut A a C c H b : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d), cut ≤ d+2*n+2*n →
      ∀ (Data : Type*) [Fintype Data] (V E k w copies : ℕ) (_ : V ≤ 2^k)
        (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data) (home : Fin E → Fin copies),
      ∃ f : Frame (Motion M q (d+2*n) copies ⊕ Raw Data V E k w)
        (Classified Data (↥B.types) V E k w ⊕
          ((Fin E × (ProductSlots q (d+2*n) ⊕ B.Bin)) ⊕ (((Cube D → Deck (d+2*n)) × B.Bin) × Fin w))),
        (let v := E + Fintype.card (Cube D → Deck (d+2*n))*Fintype.card B.Bin
         let r := Nat.clog 2 (Fintype.card B.Bin)
         f.size ≤ (300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+Fintype.card Data+1)^3 +
           (1+E*(A*(d+2*n+2*n+1)^a+2*Fintype.card B.types+3))) +
           ((1+E*(H*(d+1)^b))+(1+E*(C*(d+1)^c)+(E*r*(2*Fintype.card B.Bin+1)+
             2*(v+1)*laneCost (Nat.clog 2 v) (r+keyWidth q (d+2*n)) w)))) ∧
        HistogramRows B enum perm word hd field home f := by
  obtain ⟨cut,A,a,geom⟩ := reconstruct_frames B enum
  -- A single gate polynomial serves every input wire set and every padded row count.
  obtain ⟨C,c,moves⟩ := joint_frames B enum perm word
  obtain ⟨H,b,placed⟩ := jointRows_frames B enum perm word
  refine ⟨cut,A,a,C,c,H,b,?_⟩
  intro d hd hcut Data inst V E k w copies fit field home
  obtain ⟨g,gs,rg⟩ := geom _ (by omega) hcut Data V E k w fit field
  let pins := jointPins (V := V) (k := k) (w := w) B enum home field (M := M)
  obtain ⟨hist,hs,hm⟩ := moves d hd w copies pins
  obtain ⟨emit,em,he⟩ := placed d hd w copies pins
  let out := parallelFrame (Frame.initial Sum.inr) (parallelFrame emit hist)
  refine ⟨out.subst (withMotion B g),?_,?_⟩
  · simp only [out,Frame.subst_size,withMotion,parallelFrame_size,Frame.initial_size,zero_add]
    exact Nat.add_le_add gs (by simpa only [Fintype.card_fin] using Nat.add_le_add em hs)
  · intro P bits K input sites valid charged site rows dummy x owner names data mask short active
    obtain ⟨L,read⟩ := rg input sites valid charged site rows dummy x names data mask short
    refine ⟨L,?_⟩
    intro pick shift bin run
    let y := Sum.elim (motionWires enum pick shift) (g.eval x)
    have reads := jointReads_of_physical B enum home field input active sites L rows owner (g.eval x) hd read pick shift
    have state : run ∘ Sum.inl = g.eval x := by
      funext j
      simp [run,out,Frame.subst_eval,withMotion_eval]
    refine ⟨state.symm ▸ read,?_,?_⟩
    · intro cable
      obtain ⟨v,hv,encoded⟩ := he input active sites L rows pick shift y reads cable
      exact ⟨v,hv,fun j => by
        simpa only [run,Frame.subst_eval,withMotion_eval,out,parallelFrame_eval_inr,parallelFrame_eval_inl,y]
          using encoded j⟩
    · intro fits z
      have histOK := hm input active sites L rows pick shift y reads fits z
      simpa only [run,out,Frame.subst_eval,withMotion_eval,parallelFrame_eval_inr,y] using histOK

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCheckedGeometry

/-! # One public profile round, through the physically sewn successor

The placement bank and the sparse cable fields share the previous public gates. On every
valid histogram word the output is the complete charged site/cable table of its physical
summand, with the old pointers, new bank sites, actual widths and frozen mask available
for the next stage.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Shortening.PublicEndpoints.Successor Shortening.PublicRelative Shortening.PublicSegments
open VPVNP.VerifierNetwork ParseBatchSort BankCircuit Epoch Catalog Cover Cover.AddressCircuit
open scoped Classical

/-- Share a checked cable/record computation across the physical successor and the final flag. -/
noncomputable def physicalPass {σ Geo Fields Out : Type*} [Fintype σ] [Fintype Geo] [Fintype Fields] [Fintype Out]
    (geo : Frame σ Geo) (fields : Frame σ (Fields ⊕ Unit)) (succ : Frame (Geo ⊕ Fields) Out) :
    Frame σ (Out ⊕ Unit) :=
  let raw := parallelFrame geo fields
  let next := succ.subst (Frame.initial (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) :
    Geo ⊕ Fields → Geo ⊕ (Fields ⊕ Unit)))
  (parallelFrame next (Frame.initial (Sum.inr ∘ Sum.inr))).subst raw

private theorem pass_state {σ Geo Fields Out : Type*} [Fintype σ] [Fintype Geo] [Fintype Fields] [Fintype Out]
    (geo : Frame σ Geo) (fields : Frame σ (Fields ⊕ Unit)) (succ : Frame (Geo ⊕ Fields) Out) (x : σ → Bool) :
    (physicalPass geo fields succ).eval x ∘ Sum.inl =
      succ.eval (Sum.elim (geo.eval x) (fields.eval x ∘ Sum.inl)) := by
  funext i
  simp only [physicalPass,Function.comp_apply,Frame.subst_eval,parallelFrame_eval_inl]
  congr 1
  funext t
  cases t <;> simp

private theorem pass_guard {σ Geo Fields Out : Type*} [Fintype σ] [Fintype Geo] [Fintype Fields] [Fintype Out]
    (geo : Frame σ Geo) (fields : Frame σ (Fields ⊕ Unit)) (succ : Frame (Geo ⊕ Fields) Out) (x : σ → Bool) :
    (physicalPass geo fields succ).eval x (.inr ()) = fields.eval x (.inr ()) := by simp [physicalPass]

private theorem pass_size {σ Geo Fields Out : Type*} [Fintype σ] [Fintype Geo] [Fintype Fields] [Fintype Out]
    (geo : Frame σ Geo) (fields : Frame σ (Fields ⊕ Unit)) (succ : Frame (Geo ⊕ Fields) Out) :
    (physicalPass geo fields succ).size = geo.size + fields.size + succ.size := by simp [physicalPass]

variable {D m q : ℕ} [NeZero D] {K : Type*} [Field K]
variable (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D) (e : PaidIdentity K D m)
variable (S : Finset (HyperbolicHost (Cube D)))

set_option maxHeartbeats 1800000 in
/-- The concrete public stage is chosen before the old layout, profile and placement. A true
guard decodes precisely the complete attained histogram. The other output pins are the actual
next geometric table in the factor and bin order expected by the next reconstruction. -/
theorem checked_geometry_frames (hm : 0 < m) :
    ∃ C E C' E' G H : ℕ, ∀ {A : Type} [Fintype A] {P : Type*} {bits : P → ℕ} (d : ℕ), 1 ≤ d → ∀ (copies nSites M nSeeds k w : ℕ)
      {σ : Type*} [Fintype σ] (p : PublicPopulation.Pins (Fin M) σ k w) (col : Columns σ M D w)
      (code : A ↪ Fin (2^k)) (seed : A ≃ Fin nSeeds) (perm : Fin D → Equiv.Perm A)
      (guess : A → Fin e.count → Fin w → σ) (home : Fin nSites → Fin copies)
      (geo : Frame σ (BatchPorts q pat S d copies nSites nSeeds)),
      nSeeds ≤ 2^w → siteCapacity e nSites nSeeds ≤ 2^w → edgeCapacity e M nSeeds ≤ 2^w →
      let B := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ f : Frame σ ((Fin (edgeCapacity e M nSeeds) ⊕ Raw B (siteCapacity e nSites nSeeds)
          (edgeCapacity e M nSeeds) w w) ⊕ Unit),
        f.size ≤ geo.size + roundSourceCost (Fintype.card A) D M k w C E C' E' e.count
          (PublicPopulation.offsets p).size (PublicPopulation.frame p code).size +
          ((1+siteCapacity e nSites nSeeds)*G*(d+1)^H + (cost e M nSeeds w + 3*edgeCapacity e M nSeeds)) ∧
        ∀ (pack : Pack D P bits K) (bin : pack.layout.Edge → Option A) (positive : pack.layout.Edge → Bool)
          (oldSite : pack.layout.Site ↪ Fin nSites) (slot : pack.layout.Edge ↪ Fin M) (x : σ → Bool)
          (dummy : Fin (edgeCapacity e M nSeeds) → SiteShape e (densePack pack slot) A),
          Ready e p col code seed pack bin positive oldSite slot dummy x →
          let N := densePack pack slot
          let label := CutCircuit.denseBin pack.layout slot bin
          let rows := CutCircuit.denseRows pack.layout slot
          let pos := positive ∘ (Names.denseSlot pack.layout slot).symm
          let j := blocks N.layout label perm m
          let words := fun a t i => x (guess a t i)
          (f.eval x (.inr ()) = true ↔ Accepted e j words) ∧
          ∀ (lev : ℕ) (hl : lev+1 = d+2*pat.depth)
            (g : Placement (m := m) N label perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
            (placement : PublicPlacement pat S N label perm lev g),
            PlacementReads N label perm enum pat S home g placement oldSite seed.toEmbedding (geo.eval x) →
            ∀ (first : Fin D × Bool) (hist : Counts e N label perm),
            (∀ a t, (hist a).val t = value (words a t)) →
            SegmentReady (pat.nextSites e S) (output e N label perm pos first hist).layout
              (siteRows e N oldSite seed.toEmbedding) (outputRows e N label perm pos first hist rows seed.toEmbedding)
              dummy (g.postSites N label perm e pos hist) (segmentField enum (pat.nextSites e S) hl)
              (postMask N label perm e pos hist) ((f.eval x ∘ Sum.inl) ∘ Sum.inr) ∧
            ∀ i, (f.eval x ∘ Sum.inl) (.inl i) = true ↔
              i ∈ Set.range (outputRows e N label perm pos first hist rows seed.toEmbedding) := by
  obtain ⟨C,E,C',E',prepare⟩ := checked_fields e hm
  obtain ⟨G,H,placed⟩ := uniformOccupiedGeometry_frames enum pat e S
  refine ⟨C,E,C',E',G,H,?_⟩
  intro A _ P bits d hd copies nSites M nSeeds k w σ _ p col code seed perm guess home geo hn hs hc B
  obtain ⟨fields,hf,ef⟩ := prepare nSites M nSeeds k w p col code seed perm guess hn
  obtain ⟨sites,realize,_,hr,er⟩ := placed (A := A) (P := P) (bits := bits) d hd copies nSites M nSeeds w home seed hs hc
  refine ⟨physicalPass geo fields realize,?_,?_⟩
  · rw [pass_size]
    exact Nat.add_le_add (Nat.add_le_add_left hf _) hr
  · intro pack bin positive oldSite slot x dummy ready N label rows pos j words
    obtain ⟨hvalid,hfields⟩ := ef pack bin positive oldSite slot x dummy ready
    constructor
    · rw [pass_guard]
      exact hvalid
    · intro lev hl g pl hgeo first hist hh
      rw [pass_state]
      exact er N label perm lev hl g pl oldSite rows dummy (geo.eval x) hgeo pos first hist
        (fields.eval x ∘ Sum.inl) (hfields first hist hh (sites.eval (geo.eval x)))

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicDirectoryPadding

/-! # Concrete virtual sites for the old-band serializer

Each unused successor band row attaches to the source site of its old padded
cable. This is an existing physical site, including when the old row itself
is a hole. Its address is already present in the source-pointer column. A
seed-bank row uses its actual template source.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDirectory

open Crossing SeedIntervals StaticRows PublicEndpoints PublicEndpoints.Successor Packing DirectoryCircuit
open scoped Classical

variable {D m V E nSeeds : ℕ} {K : Type*} [Field K] [NeZero D] (e : PaidIdentity K D m)
    {P : Type*} {bits : P → ℕ} (pack : Pack D P bits K) (rows : pack.layout.Edge ↪ Fin E)
    (oldDummy : Fin E → pack.layout.Site) {A : Type} [Fintype A] (seed : A ≃ Fin nSeeds)

private noncomputable def publicOrdinal (n : ℕ) : Fin n ≃ Fin n :=
  (Fintype.equivFin (Fin n)).trans (finCongr (Fintype.card_fin n))

private theorem publicOrdinal_slot {n : ℕ} (i : Fin n) : publicOrdinal n (Names.rowSlot i) = i :=
  (publicOrdinal n).apply_symm_apply _

/-- Chosen physical dummy site for every reserved successor cable slot. -/
noncomputable def nextDummy (i : Fin (edgeCapacity e E nSeeds)) : SiteShape e (densePack pack rows) A :=
  match (candidateEquiv e E seed).symm (publicOrdinal _ i) with
  | .inl r => .inl ((Names.layout pack.layout rows oldDummy).src (Names.rowSlot r.1))
  | .inr (a,u) => .inr ⟨a,templateSrc e u⟩

omit [NeZero D] [Fintype A] in
/-- The required padding pointer equals the genuine old source-pointer field, without any
test of occupancy or lookup in the expanded successor table. -/
theorem nextDummy_band (oldSite : pack.layout.Site ↪ Fin V) (r : Serializer.Row E D) :
    (siteRows e (densePack pack rows) oldSite seed.toEmbedding (nextDummy e pack rows oldDummy seed
      (Names.rowSlot (bandCandidate e nSeeds r.2.2 r.1 r.2.1)))).val =
      (storedSite pack.layout oldSite rows oldDummy r.1 true).val := by
  rw [← candidateEquiv_old e E seed r]
  simp only [nextDummy,publicOrdinal_slot,Equiv.symm_apply_apply]
  rfl

omit [NeZero D] [Fintype A] in
/-- A word large enough for the multiplied total old width works for every moved
bin and every next profile, including characteristic-dependent paid templates. -/
theorem bin_room {w S : ℕ} (bin : pack.layout.Edge → Option A)
    (total : (∑ c, pack.layout.width c) ≤ S)
    (word : Nat.clog 2 (widthMultiplier e*S+1) ≤ w) (a : A) :
    widthMultiplier e * count pack.layout bin a < 2^w := by
  have bound : count pack.layout bin a ≤ S := by
    rw [count_eq_sum]
    exact (Finset.sum_le_sum fun _ _ => by split <;> omega).trans total
  exact (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ bound)).trans_le
    ((Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) word))

end Shortening.PublicDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicPreBatch

/-!
# Assembling the actual pack-site inputs from selected motions and raw site rows

The one-hot choice is rewired by the fixed permutation of candidate numbers.
All old site and common translation wires are copied from the same raw geometry
and motion bank used by the histogram. Only the complete seed table needs
literal gates. Unoccupied old site names may contain arbitrary bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Epoch Catalog Cover Cover.AddressCircuit PublicSegments Crossing
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

variable {D q : ℕ} {S : Finset (HyperbolicHost (Cube D))} {M Data : Type*} {A : Type}
variable [Fintype M] [Fintype Data]

/-- The actual producer input: one selected candidate and shift per pack,
plus the raw stable site and cable fields of the preceding geometry. -/
abbrev PreInput (M Data : Type*) (q l copies sites edges k w : ℕ) :=
  Motion M q l copies ⊕ Raw Data sites edges k w

/-- Fixed seed metadata for every reserved geometric address, including seeds
whose cable population is zero. -/
noncomputable def seedBits (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D) {l seeds : ℕ}
    (seed : A ≃ Fin seeds) (code : A → Fin pat.bins) (tile : A → Cube D → Deck l)
    (i : Fin seeds) : Fin pat.bins ⊕ ProductSlots q l → Bool :=
  Sum.elim (fun b => decide (b=code (seed.symm i))) (productWires l (tile (seed.symm i) ∘ enum))

/-- Wire interpretation of every prepared row column. No data-dependent
gather occurs at the old site rows. -/
noncomputable def preFields (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D) {d copies sites edges k w seeds : ℕ}
    (motion : M ≃ Fin pat.moves) (field : FieldBit (↥S) (Cube D) (d+2*pat.depth+2*pat.depth) → Data)
    (seed : A ≃ Fin seeds) (code : A → Fin pat.bins) (tile : A → Cube D → Deck (d+2*pat.depth))
    (x : PreInput M Data q (d+2*pat.depth) copies sites edges k w → Bool) :
    BatchPorts q pat S d copies sites seeds → Bool
  | .inl (i,.inl u) => x (.inl (i,.inl (motion.symm u)))
  | .inl (i,.inr j) => x (.inl (i,.inr j))
  | .inr (.inl (r,.inl t)) => x (.inr (.inr (.inl (r,field (.inl t)))))
  | .inr (.inl (r,.inr (i,j))) => x (.inr (.inr (.inl (r,field (.inr (enum i,j))))))
  | .inr (.inr (i,j)) => seedBits enum pat seed code tile i j

/-- Literal seed rows cost one gate per actual seed bit. Every copy bank and
every old site payload is forwarded by a wire. The same circuit accepts all
geometric branches at the chosen dimensions. -/
theorem preBatchPorts_frames (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (d copies sites edges k w : ℕ) (motion : M ≃ Fin pat.moves)
    (field : FieldBit (↥S) (Cube D) (d+2*pat.depth+2*pat.depth) → Data) {seeds : ℕ}
    (seed : A ≃ Fin seeds) (code : A → Fin pat.bins) (tile : A → Cube D → Deck (d+2*pat.depth)) :
    ∃ f : Frame (PreInput M Data q (d+2*pat.depth) copies sites edges k w) (BatchPorts q pat S d copies sites seeds),
      f.size ≤ seeds*(pat.bins+90*q*(d+2*pat.depth+1)) ∧
      ∀ x, f.eval x = preFields enum pat motion field seed code tile x := by
  let X := PreInput M Data q (d+2*pat.depth) copies sites edges k w
  let Y := Fin seeds × (Fin pat.bins ⊕ ProductSlots q (d+2*pat.depth))
  let lits (j : Y) : Expr X := .const (seedBits enum pat seed code tile j.1 j.2)
  let bank := (Frame.initial (id : X → X)).step lits
  let pin : BatchPorts q pat S d copies sites seeds → X ⊕ Y
    | .inl (i,.inl u) => .inl (.inl (i,.inl (motion.symm u)))
    | .inl (i,.inr j) => .inl (.inl (i,.inr j))
    | .inr (.inl (r,.inl t)) => .inl (.inr (.inr (.inl (r,field (.inl t)))))
    | .inr (.inl (r,.inr (i,j))) => .inl (.inr (.inr (.inl (r,field (.inr (enum i,j))))))
    | .inr (.inr j) => .inr j
  refine ⟨bank.withInput.select pin,?_,?_⟩
  · simp only [Frame.select_size,Frame.withInput_size]
    apply (Frame.step_size_le (Frame.initial id) lits 1 (fun _ => le_rfl)).trans_eq
    simp [Y,ProductSlots,StackFrame.Slots,OAI.Computability.BorderVNP.Cover.AddressCircuit.width]; ring_nf; simp
  · intro x
    funext j
    rcases j with ⟨i,u|u⟩ | ⟨r,t|⟨i,j⟩⟩ | ⟨s,j⟩ <;>
      simp only [Frame.select_eval,pin,Frame.withInput_eval_inl,Frame.withInput_eval_inr,bank,
        Frame.step_eval,lits,Expr.eval,preFields]

/-- Reading a genuine lifted site in the raw table supplies exactly the
normalized tag and modular carry used by the geometric row circuit. -/
theorem siteAtBits_lift {S : Finset (HyperbolicHost (Cube D))} {z : ℕ} (hz : 0 < z)
    (u : HyperbolicHost (Cube D)) (x : SurfaceHost (Cube D) z) (proj : productProjection z u = x)
    (hx : relativeAt z hz x ∈ S) (hu : normalize u ∈ S) :
    siteAtBits hz x hx = Sum.elim (fun t => decide (t=(⟨normalize u,hu⟩ : ↥S)))
      (fun j => deckWires z (carry u j.1 : Deck z) j.2) := by
  subst x
  cases z with
  | zero => omega
  | succ z => rfl

variable {P : Type*} {bits : P → ℕ} {K : Type*} [Field K] {m : ℕ} [NeZero D] [Fintype A]

omit [Fintype M] [Fintype Data] [Field K] [Fintype A] in
/-- At each occupied site the copied input wires are exactly its actual
selected motion, posttranslation, catalog tag and tile. At each seed the
literal bank names the geometric chart and its tile. -/
theorem preFields_reads [DecidableEq M] (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    {d lev copies sites edges seeds k w : ℕ} (home : Fin sites → Fin copies)
    (g : CombiningStep.Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
    (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (seed : A ≃ Fin seeds)
    (motion : M ≃ Fin pat.moves) (field : FieldBit (↥S) (Cube D) (d+2*pat.depth+2*pat.depth) → Data)
    (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*pat.depth))
    (code : A → Fin pat.bins) (tile : A → Cube D → Deck (d+2*pat.depth))
    (raw : Raw Data sites edges k w → Bool) (hz : 0 < d+2*pat.depth+2*pat.depth)
    (pos : N.layout.Site → SurfaceHost (Cube D) (d+2*pat.depth+2*pat.depth))
    (valid : ∀ v, relativeAt _ hz (pos v) ∈ S) (proj : ∀ v, productProjection _ (a.oldLift v) = pos v)
    (payload : ∀ v j, raw (.inr (.inl (old v,field j))) = siteAtBits hz (pos v) (valid v) j)
    (chosen : ∀ v, motion (pick (home (old v))) = a.copyMotion v)
    (post : ∀ v i, shift (home (old v)) i = (a.oldDeck v i : Deck (d+2*pat.depth)))
    (hc : ∀ s, code s = a.code s) (ht : ∀ s i, tile s i = (a.deck s i : Deck (d+2*pat.depth))) :
    PlacementReads N bin perm enum pat S home g a old seed.toEmbedding
      (preFields enum pat motion field seed code tile (Sum.elim (motionWires enum pick shift) raw)) := by
  constructor
  · intro v
    have hp (t) := congrFun (siteAtBits_lift hz (a.oldLift v) (pos v) (proj v) (valid v) (a.oldType v)) t
    funext j
    rcases j with j | t | ⟨i,j⟩ | ⟨i,j⟩
    · change decide (motion.symm j = pick (home (old v))) = decide (j = a.copyMotion v)
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,← chosen v,motion.symm_apply_eq]
    · exact (payload v (.inl t)).trans (hp (.inl t))
    · change deckWires _ (shift (home (old v)) (enum i)) j = _
      rw [post]
      rfl
    · exact (payload v (.inr (enum i,j))).trans (hp (.inr (enum i,j)))
  · intro s j
    rcases j with b | ⟨i,j⟩
    · change decide (b=code (seed.symm (seed s))) = decide (b=a.code s)
      rw [seed.symm_apply_apply,hc]
    · change deckWires _ (tile (seed.symm (seed s)) (enum i)) j = _
      rw [seed.symm_apply_apply,ht]
      rfl

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicPopulationCandidatePhysicalTables

/-! # The deck selector's candidate tables on actual joined cables

All packs share one endpoint join. Partitioning stable row names by their
original owner counts every reserved row exactly once in the gate bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PreparedBins PackMotions
open PublicPopulation ParseBatchSort Hecke
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (perm : Fin m → Equiv.Perm (Cube D)) (word : Fin m → ProductSample (lattice 1) elliptic (Cube D) n)

/-- The disjoint row fibers account for exactly the reserved cable names. -/
theorem candidateRows_card {E copies : ℕ} (home : Fin E → Fin copies) :
    ∑ i, Fintype.card {u // home u=i} = E := by
  simpa only [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr (Equiv.sigmaFiberEquiv home)

set_option maxHeartbeats 1000000 in
/-- Every candidate in the selection table has the true width sum of its original pack.
The complete circuit precedes the physical labels and every execution of the selector. -/
theorem physicalPackTables_frames :
    ∃ A p : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) {Data : Type*} [Fintype Data]
      (V E k w copies : ℕ) (home : Fin E → Fin copies)
      (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data),
      ∃ f : Frame (Classified Data (↥B.types) V E k w) (PackTables B.Bin q (d+2*n) m w copies),
        (∀ T : ℕ, E ≤ T → w ≤ Nat.clog 2 (T+1) →
          let vol := Fintype.card (Cube D → Deck (d+2*n))
          f.size ≤ 1 + (E+copies*(vol+1))*A*(Nat.clog 2 (T+vol+2)+1)^p) ∧
        ∀ {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : Labels B input active sites) (rows : (parallelPacks input).layout.Edge ↪ Fin E)
          (_ : ∀ e, home (rows e) = e.1) (x : Classified Data (↥B.types) V E k w → Bool),
          PhysicalReads B enum (by omega) field input active sites L rows x →
          let bin := fun i j => candidateTag B input active sites L i (perm j) (word j)
          (∀ i j b, SeedIntervals.count (input i).layout (bin i j) b < 2^w) →
          ∀ i j b (g : Fin q → Deck (d+2*n)),
            value (fun s => f.eval x (i,j,b,g,s)) =
              SeedIntervals.count (input i).layout (bin i j) (g ∘ enum.symm,b) := by
  obtain ⟨A,p,frames⟩ := packTables_frames B enum perm word
  refine ⟨A,p,?_⟩
  intro d hd Data instData V E k w copies home field
  let pins := fun i => candidatePins B enum (V := V) (k := k) (w := w) home i field
  obtain ⟨f,size,sem⟩ := frames d hd w copies pins
  refine ⟨f,?_,?_⟩
  · intro T hT hw vol
    have hr (i : Fin copies) : Fintype.card {u // home u=i} ≤ T := by
      exact (Fintype.card_subtype_le _).trans (by simpa only [Fintype.card_fin] using hT)
    simpa only [candidateRows_card] using size T hr hw
  · intro P bits K input active sites L rows owner x physical bin fits
    exact sem input active sites L (fun i => candidateSlot home i input rows owner) x
      (fun i => candidateReads_of_physical B enum home i field input rows owner active sites L x hd physical) fits

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedFields

/-! # Address and directory tags on frozen site-local packet words

The public site history marks precisely the fields to be relocated. A final
pass adds the site's absolute bit offset or its merged one-copy directory
offset to those words. Other scalar fields are copied verbatim. The tag order
is fixed by the sparse record schema, including all routes in a profile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse BankPacket Word

/-- Whether a stored public word is copied, shifted in the local bit bank, or
shifted in the merged one-copy box directory. -/
inductive Kind where | plain | bitAddress | boxID
  deriving DecidableEq

/-- Execute the relocation designated for one stored word. -/
def Kind.move (offset boxOffset : ℕ) : Kind → ℕ → ℕ
  | .plain,n => n
  | .bitAddress,n => offset+n
  | .boxID,n => boxOffset+n

private def plain (xs : List ℕ) := xs.map (fun n => (Kind.plain,n))

private def port (p : Port) : List (Kind × ℕ) :=
  [(.bitAddress,p.base),(.plain,p.copyStride),(.plain,p.laneStride)]

private def route (r : Route) : List (Kind × ℕ) := plain [r.term,r.lanes] ++ port r.original ++ port r.compact

/-- Annotate the actual packet fields of one frozen local row. -/
def marked : Record → List (Kind × ℕ)
  | .zero n w p => plain [0,n,w] ++ port p
  | .equal n w p q => plain [1,n,w] ++ port p ++ port q
  | .box i b n d => [(.plain,2),(.boxID,i),(.bitAddress,b),(.plain,n),(.plain,d)]
  | .profile n s w h rs => plain [3,n] ++ port s ++ plain [w] ++ plain (h.length :: h) ++
      ((.plain,rs.length) :: rs.flatMap route)

private theorem plain_move (off id : ℕ) (xs : List ℕ) :
    (plain xs).map (fun w => w.1.move off id w.2) = xs := by
  simp [plain,List.map_map,Function.comp_def,Kind.move]

private theorem route_move (off id : ℕ) (r : Route) :
    (route r).map (fun w => w.1.move off id w.2) = Packet.route (r.shift off) := rfl

/-- The final address pass writes the exact canonical words of the relocated row. -/
theorem marked_move (off id : ℕ) (r : Record) :
    (marked r).map (fun w => w.1.move off id w.2) = Packet.record ((r.shift off).rebaseBox id) := by
  cases r with
  | zero | equal | box => rfl
  | profile n s w h rs =>
    simp only [marked,Record.shift,Record.rebaseBox,Packet.record,Packet.fieldList,Packet.vector,
      List.map_append,List.map_cons,plain_move,List.map_flatMap,List.flatMap_map,List.length_map]
    congr 2

/-- All stored site blocks carry their own relocation information, independent of which
final cell receives the site. -/
def Site.markedWords (s : Site) := s.rows.flatMap marked

/-- Applying the scalar relocator to the flattened history gives precisely the body's
actual tagged packet payload, in its stable observation order. -/
theorem Site.markedWords_move (s : Site) (off id : ℕ) :
    s.markedWords.map (fun w => w.1.move off id w.2) = (s.placedRows off id).flatMap Packet.record := by
  simp only [Site.markedWords,Site.placedRows,List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr
  intro r _
  exact marked_move off id r

/-- Growing the retained history preserves all prior marked words and appends only
the concrete new interval descriptors. -/
theorem Site.markedWords_retain (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).markedWords = s.markedWords ++ cuts.flatMap (marked ∘ Slice.record s) := by
  simp only [Site.markedWords,Site.retain_rows,List.flatMap_append,List.flatMap_map,Function.comp_def]

/-- Number of frozen public words added by an interval layer. -/
theorem Site.markedWords_growth (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).markedWords.length = s.markedWords.length + 9*cuts.length := by
  rw [s.markedWords_retain,List.length_append,List.length_flatMap]
  change _ + (cuts.map (fun _ => 9)).sum = _
  simp [Nat.mul_comm]

variable {I : Type*}

private def rawCode (xs : List (WidthExpr I)) := xs.map (fun v => (Kind.plain,v))

private def portCode (p : PortCode I) : List (Kind × WidthExpr I) :=
  [(.bitAddress,p.base),(.plain,p.copyStride),(.plain,p.laneStride)]

private def routeCode (r : RouteCode I) : List (Kind × WidthExpr I) :=
  rawCode [r.term,r.lanes] ++ portCode r.original ++ portCode r.compact

/-- Tags and expressions emitted by the same circuit that creates a seed packet. -/
def markedCode : RecordCode I → List (Kind × WidthExpr I)
  | .zero n w p => rawCode [.const 0,n,w] ++ portCode p
  | .equal n w s t => rawCode [.const 1,n,w] ++ portCode s ++ portCode t
  | .box i b n d => [(.plain,.const 2),(.boxID,i),(.bitAddress,b),(.plain,n),(.plain,d)]
  | .profile n s w h rs => rawCode [.const 3,n] ++ portCode s ++ rawCode [w] ++
      rawCode (.const h.length :: h) ++ ((.plain,.const rs.length) :: rs.flatMap routeCode)

/-- The compiled seed packet's plain numeric operands are exactly the projection of
the frozen, tagged program. -/
theorem markedCode_words (r : RecordCode I) : (markedCode r).map Prod.snd = r.words := by
  cases r with
  | zero | equal | box => rfl
  | profile n s w h rs =>
    simp only [markedCode,RecordCode.words,rawCode,List.map_append,List.map_map,Function.comp_def,
      List.map_cons,List.map_nil,List.map_flatMap]
    congr 2
    simp

/-- Evaluating the annotated program produces exactly the tags of the real local record.
Thus a previously generated seed site can later be retained without reparsing a private box. -/
theorem markedCode_eval (r : RecordCode I) (x : I → ℕ) :
    (markedCode r).map (fun w => (w.1,w.2.eval x)) = marked (r.read x) := by
  cases r with
  | zero | equal | box => rfl
  | profile n s w h rs =>
    simp only [markedCode,RecordCode.read,marked,plain,rawCode,List.map_append,List.map_map,
      List.map_cons,List.map_nil,List.map_flatMap,List.flatMap_map,List.length_map,Function.comp_def,WidthExpr.eval]
    congr 2

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRoutingOutputs

/-! # The packed geometry result array consumed by routing

The cable triples come first. The suffix contains the source/destination supplied
offsets, each cell's supplied length, zeroed per-cell private counters, original
site placement pairs, and live grouped-port placement pairs. Any additional
geometry output and the validity flag follow these fixed regions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddressCircuit CellAddressViews ParseBatchSort VPVNP.VerifierNetwork GeometryFrameEncoding
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0151 (pad pad_value pad_size)
open scoped Classical

variable {s m n C d k w J A o : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Five successive routing subarrays. The last two carry pairs per original or live site. -/
abbrev Column (m C J A : ℕ) := ((((Fin m × Fin 2) ⊕ Fin C) ⊕ Fin C) ⊕ (Fin J × Fin 2)) ⊕ (Fin A × Fin 2)

/-- Word length after the cable triples and before further geometry results. -/
def count (m C J A : ℕ) := m*2+C+C+J*2+A*2

/-- Public order agrees with the native pointer arithmetic. -/
def order : Column m C J A ≃ Fin (count m C J A) :=
  (((((finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).sumCongr (Equiv.refl _)).trans
    finSumFinEquiv).sumCongr finProdFinEquiv |>.trans finSumFinEquiv).sumCongr finProdFinEquiv |>.trans finSumFinEquiv

private abbrev Work (σ : Type*) (m n C k w : ℕ) :=
  σ ⊕ ((End m n × Fin k) ⊕ (SuppliedOffsets.Result m n C × Fin w))

private noncomputable def prepared : Frame σ (Work σ m n C k w) :=
  (parallelFrame (labels F) (SuppliedOffsets.frame F)).withInput

/-- Choose source on column zero and destination on column one. -/
def endpoint (i : Fin m) (c : Fin 2) : End m n := .inl (if c=0 then .inl i else .inr i)

private def bits (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin A → Fin n) :
    Column m C J A → Fin w → Expr (Work σ m n C k w)
  | .inl (.inl (.inl (.inl (i,c)))),j => .input (.inr (.inr (.inl (endpoint i c),j)))
  | .inl (.inl (.inl (.inr c))),j => .input (.inr (.inr (.inr c,j)))
  | .inl (.inl (.inr _)),_ => .const false
  | .inl (.inr (i,c)),j =>
    if c=0 then pad hk (fun u => .input (.inl (F.owner (old i) u))) j else .const false
  | .inr (i,c),j =>
    if c=0 then pad hk (fun u => .input (.inr (.inl (.inr (ports i),u)))) j
    else .input (.inr (.inr (.inl (.inr (ports i)),j)))

/-- Geometric routing suffix, with rows encoded most-significant-bit first. -/
noncomputable def tail (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin A → Fin n) :
    Frame σ (Fin (count m C J A) × Fin w) :=
  (prepared F).step fun q => bits F hk old ports (order.symm q.1) q.2

/-- Numerical interpretation of the native routing suffix. -/
noncomputable def entry (old : Fin J → Fin s) (ports : Fin A → Fin n) (x : σ → Bool) :
    Column m C J A → ℕ
  | .inl (.inl (.inl (.inl (i,c)))) => value fun j => (SuppliedOffsets.frame F).eval x (.inl (endpoint i c),j)
  | .inl (.inl (.inl (.inr c))) => value fun j => (SuppliedOffsets.frame F).eval x (.inr c,j)
  | .inl (.inl (.inr _)) => 0
  | .inl (.inr (i,c)) => if c=0 then (data F x).owner (old i) else 0
  | .inr (i,c) => if c=0 then (data F x).loc (.inr (ports i))
    else value fun j => (SuppliedOffsets.frame F).eval x (.inl (.inr (ports i)),j)

private theorem zero_value : ∀ w, value (fun _ : Fin w => false) = 0
  | 0 => rfl
  | w+1 => by simp [value,zero_value w]

/-- Every routing suffix word decodes to the computed placement or offset, including
the concrete zero-initialization of the private prefix pass. -/
theorem tail_value (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin A → Fin n) (x : σ → Bool)
    (i : Column m C J A) :
    value (fun j => (tail F hk old ports).eval x (order i,j)) = entry F old ports x i := by
  simp only [tail,Frame.step_eval,Equiv.symm_apply_apply]
  rcases i with ((((⟨i,c⟩ | c) | c) | ⟨i,c⟩) | ⟨i,c⟩)
  · simp [bits,entry,prepared,StatementCircuit.Expr.eval]
  · simp [bits,entry,prepared,StatementCircuit.Expr.eval]
  · exact zero_value w
  · by_cases h : c=0
    · simp only [bits,entry,h,ite_true]
      change wordValue ((prepared F).eval x) (pad hk _) = _
      rw [pad_value]
      simp [wordValue,prepared,StatementCircuit.Expr.eval,data,Function.comp_def]
    · simpa only [bits,entry,ite_eq_right h,StatementCircuit.Expr.eval] using zero_value w
  · by_cases h : c=0
    · simp only [bits,entry,h,ite_true]
      change wordValue ((prepared F).eval x) (pad hk _) = _
      rw [pad_value]
      simp [wordValue,prepared,StatementCircuit.Expr.eval,data]
    · simp [bits,entry,h,prepared,StatementCircuit.Expr.eval]

/-- The two arrays run on the same physical input and precede the caller's further
geometry outputs. The caller's validity bit remains the validity bit of the full program. -/
noncomputable def full (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin A → Fin n) (rest : Frame σ (Outputs o w)) :
    Frame σ (Outputs (m*3+(count m C J A+o)) w) :=
  GeometryOutput.prepend (CableTriples.frame F hk le_rfl) (GeometryOutput.prepend (tail F hk old ports) rest)

/-- Sharing the two address circuits, the routing suffix uses at most one additional
expression node per result bit. -/
theorem tail_size (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin A → Fin n) :
    (tail F hk old ports).size ≤ (labels F).size+(SuppliedOffsets.frame F).size+(count m C J A)*w := by
  have h (i : Column m C J A) (j : Fin w) : (bits F hk old ports i j).size ≤ 1 := by
    rcases i with ((((⟨i,c⟩ | c) | c) | ⟨i,c⟩) | ⟨i,c⟩)
    all_goals simp only [bits]
    all_goals first | exact le_rfl | (split <;> first | exact le_rfl | exact le_of_eq (pad_size _ _ (fun _ => rfl) _))
  have hh := Frame.step_size_le (prepared F) (fun q : Fin (count m C J A) × Fin w =>
    bits F hk old ports (order.symm q.1) q.2) 1 (fun q => h _ _)
  simpa only [tail,prepared,Frame.withInput_size,parallelFrame_size,Fintype.card_prod,Fintype.card_fin,Nat.mul_one] using hh

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCableColumns

/-! # Native public cable and delivery columns

Geometry emits three consecutive words per sparse cable. The subsequent
compacting writer installs seven consecutive words per nonempty delivery.
The cable array survives the disjoint delivery stores.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Cube.LabelIndex CellAddressCircuit ParseBatchSort RoutingISA VPVNP.BurstRAM DiagonalResidueRAM

variable {s m n C d k w b W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Decoding the native geometry outputs yields the same triple as the endpoint lookup. -/
theorem cableAt_outputs (hk : k ≤ b) (hw : w ≤ b) (outFit : b ≤ W) (x : σ → Bool)
    (l : Cube.LabelIndex.Layout) (mz : Memory W)
    (outputs : ∀ a : Fin (m*3), mz (l.cables+a.val) = word W (value fun j => (frame F hk hw).eval x (a,j)))
    (i : Fin m) : cableAt l (readings mz) i = row F x i := by
  have col (c : Fin 3) : readings mz (l.cables+i.val*3+c.val) = get (row F x i) c := by
    have raw := outputs (index i c)
    rw [index_val,frame_value] at raw
    have hfit := (value_lt (fun j => (frame F hk hw).eval x (index i c,j))).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) outFit)
    rw [frame_value] at hfit
    change (mz (l.cables+i.val*3+c.val)).val = _
    rw [← Nat.add_assoc] at raw
    exact (congrArg Fin.val raw).trans (word_val _ _ hfit)
  have a := col 0
  have b := col 1
  have c := col 2
  cases r : row F x i with
  | mk v u t =>
    rw [r] at a b c
    change Cube.LabelIndex.Cable.mk _ _ _ = _
    congr 1

/-- The complete geometry output is unchanged at an address outside the compact data writes. -/
theorem published_outside (mz : Memory W) (head base : ℕ) (rows : List Directory.Row)
    (a : ℕ) (different : a ≠ head+9) (outside : a < base ∨ base+7*rows.length ≤ a) :
    Directory.ISA.publish mz head base rows a = mz a := by
  rw [Directory.ISA.publish,Function.update_of_ne different,Directory.ISA.putWords_outside]
  simpa only [Directory.ISA.encodeRows_length] using outside

/-- Cable columns are immutable during publication of the separate delivery directory. -/
theorem cableAt_publish (mz : Memory W) (head : ℕ) (l : Cube.LabelIndex.Layout) (rows : List Directory.Row)
    (header : head+9 < l.cables)
    (separate : l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*rows.length ≤ l.cables)
    (i : Fin l.cableCount) :
    cableAt l (readings (Directory.ISA.publish mz head l.deliveries rows)) i = cableAt l (readings mz) i := by
  have col (j : Fin 3) : Directory.ISA.publish mz head l.deliveries rows (l.cables+i.val*3+j.val) =
      mz (l.cables+i.val*3+j.val) := by
    have := i.isLt
    have := j.isLt
    exact published_outside mz head l.deliveries rows _ (by omega) (by omega)
  change Cube.LabelIndex.Cable.mk _ _ _ = Cube.LabelIndex.Cable.mk _ _ _
  have hs := congrArg Fin.val (col 0)
  have hd := congrArg Fin.val (col 1)
  have hw := congrArg Fin.val (col 2)
  congr 1

/-- The chooser reads exactly the receiving cell and width of each nonempty delivery. -/
theorem deliveryAt_publish (mz : Memory W) (head : ℕ) (l : Cube.LabelIndex.Layout) (rows : List Directory.Row)
    (before : head+9 < l.deliveries) (i : Fin rows.length) (fits : ∀ a ∈ rows[i.val].words, a < 2^W) :
    deliveryAt l (readings (Directory.ISA.publish mz head l.deliveries rows)) i =
      (rows[i.val].cell,rows[i.val].width) :=
  congrArg (fun r : Directory.Row => (r.cell,r.width)) (Transmission.DataWriter.demandAt_published mz head l.deliveries rows before i fits)

/-- For a nonempty data row, its destination lies in the finite cell table because
a real lane recovers a private description or an original team/site key. -/
theorem delivery_cell_lt (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (bound : D.DestinationBounds)
    (legal : ∀ key, (D.keyPlacement pp lp key).1 < C) (i : Fin (D.directory pp lp).length) :
    (D.directory pp lp)[i.val].cell < C := by
  have pos : 0 < (D.directory pp lp)[i.val].width := ((D.mem_directory_iff pp lp _).mp
    (List.getElem_mem i.isLt)).choose_spec.2.2
  let bit : D.PopulatedBit pp lp := ⟨i,⟨0,pos⟩⟩
  let raw := D.rawBit pp lp bit
  have eq := (D.destinationKey_placement pp lp bound raw).1
  have actual := congrArg Directory.Row.cell (D.populatedRow pp lp i)
  exact (actual.trans eq) ▸ legal _

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteScalarRoundCell

/-! # Finite-field cell return from the checked compact input writer

The suffix of the actual external assignment contains one Boolean word per
subtotal digit. The already installed compact word writer reads that entire
suffix once. Its field-valued private call supplies precisely the coefficient
needed by the original local bit network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteScalarRounds

open Crossing FieldDirectory.Copies VPVNP.BurstRAM RoutingISA
open scoped Classical BigOperators

variable {F : Type*} [Field F] [Fintype F] {w d : ℕ}

omit [Field F] in
/-- The physical subtotal array is exactly the bit-major word supplied to the
existing compact writer, at every index of the source interval. -/
theorem stream_eq_ofFn (c : Index F → Fin d → Bool) :
    stream F c = List.ofFn fun i : Fin (d*Fintype.card F) => claimBits d c i.val := by
  rw [List.ofFn_mul]
  unfold stream
  congr 2
  funext j
  apply congrArg List.ofFn
  funext v
  have he : j.val*Fintype.card F+v.val = (finProdFinEquiv (j,v)).val := by
    change _ = v.val+Fintype.card F*j.val
    ring
  change c v j = claimBits d c (j.val*Fintype.card F+v.val)
  rw [he]
  simp only [claimBits,(finProdFinEquiv (j,v)).isLt,dite_true,Fin.eta,Equiv.symm_apply_apply]

omit [Field F] in
/-- An exact source directory suffices for the existing physical word writer. -/
theorem source (m : Memory w) (start : ℕ) (c : Index F → Fin d → Bool)
    (read : ∀ j : Fin (d*Fintype.card F), (m (start+j.val)).val = (claimBits d c j.val).toNat) :
    CompactWrite.Source m start (stream F c) := by
  rw [stream_eq_ofFn]
  intro i hi
  have h := read ⟨i,by simpa using hi⟩
  simpa only [List.getElem_ofFn] using h

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits) {copies : ℕ}

/-- After the true subtotal suffix has been packed by the native writer, the
one private callback contributes the entire field multiplier for this cell. -/
theorem returned_cell (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (c : Index F → Fin d → Bool)
    (hw : 0<w) (e : TeamRAM.Event w) (fuel : ℕ)
    (words : e.old = CompactFrame.pack w (stream F c)) (choices : e.choices = [])
    (fits : 2*d*Fintype.card F < fuel) :
    let B := directory N sites table copies d
    let z := bank N a x (claimBits d c)
    (B.weight z : F) * (FieldProcessor.returned (routine F) (result F) fuel e).getD 0 =
      scan N sites table d a x c := by
  intro B z
  rw [event_value F hw c e fuel words fits,choices]
  exact FieldScalar.checked_product N sites table a x c

/-- Summing the joint reports in the actual field callback recovers precisely
the repeated local tensor product, with no factor for rejected reports. -/
theorem sum_returns (sites : List N.Site) (table : N.Tables F) (hw : 0<w)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (fuel : ℕ) :
    let d := Nat.clog 2 (copies*sites.length+1)
    ∀ e : (Index F → Fin d → Bool) → TeamRAM.Event w,
      (∀ c, (e c).old = CompactFrame.pack w (stream F c) ∧ (e c).choices = []) →
      2*d*Fintype.card F < fuel →
      (∑ c, ((directory N sites table copies d).weight (bank N a x (claimBits d c)) : F) *
        (FieldProcessor.returned (routine F) (result F) fuel (e c)).getD 0) =
      ∏ i, (sites.map (N.read table (a i) (x i))).prod := by
  intro d e he hf
  exact (Finset.sum_congr rfl fun c _ => returned_cell N sites table a x c hw (e c) fuel (he c).1 (he c).2 hf).trans
    (sum_scan N sites table a x)

end FiniteScalarRounds

end BorderVNP
end Computability
end OAI

end
