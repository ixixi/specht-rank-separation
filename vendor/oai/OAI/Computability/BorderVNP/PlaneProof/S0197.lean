module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0188
public import OAI.Computability.BorderVNP.PlaneProof.S0178
public import OAI.Computability.BorderVNP.PlaneProof.S0132
public import OAI.Computability.BorderVNP.PlaneProof.S0186
public import OAI.Computability.BorderVNP.PlaneProof.S0187
public import OAI.Computability.BorderVNP.PlaneProof.S0019
public import OAI.Computability.BorderVNP.PlaneProof.S0095
public import OAI.Computability.BorderVNP.PlaneProof.S0155

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicRelativePlacement

/-!
# Exact site descriptors of every physical shortening profile

The packed input stores each copy motion and translation once, each retained
site's old catalog and tile at its existing row, and each seed's bin and tile
at its own address. The output at the existing static site number is proved
equal to the tile and catalog of the sewn placement for every public histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Catalog Epoch Crossing CombiningStep Cover Cover.AddressCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type*} [Fintype I] {q D m : ℕ} [NeZero D] {K : Type*} [Field K]

private noncomputable def atNamedRow {X Y : Type*} {n : ℕ} (name : X ↪ Fin n)
    (value : X → Y → Bool) (r : Fin n) (j : Y) : Bool :=
  if h : ∃ x, name x = r then value h.choose j else false

private theorem atNamedRow_eval {X Y : Type*} {n : ℕ} (name : X ↪ Fin n)
    (value : X → Y → Bool) (x : X) (j : Y) : atNamedRow name value (name x) j = value x j := by
  have h : ∃ u, name u = name x := ⟨x,rfl⟩
  simp only [atNamedRow,dite_eq_left h,name.injective h.choose_spec]

variable {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A] (N : Pack D P bits K)
variable (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

/-- Packing the genuine geometric fields uses each actual row's stable name.
Unused input site and seed rows are zero-filled, including empty catalogs. -/
noncomputable def placementInput (enum : Fin q ≃ I) (p : Pattern I D) (S : Finset (HyperbolicHost I))
    (d lev : ℕ) (g : Placement (m := m) N bin perm I (SurfaceHost I (lev+1)))
    (a : PublicPlacement p S N bin perm lev g) {copies sites seeds : ℕ}
    (old : N.layout.Site ↪ Fin sites) (seed : A ↪ Fin seeds) (pick : Fin copies → Fin p.moves)
    (shift : Fin copies → I → gamma 1) : BatchPorts q p S d copies sites seeds → Bool :=
  Sum.elim (fun j => Sum.elim (fun n => decide (n=pick j.1))
    (productWires _ fun i => (shift j.1 (enum i) : Deck _)) j.2)
    (Sum.elim (fun j => atNamedRow old (fun v => Sum.elim
      (fun t => decide (t=(⟨normalize (a.oldLift v),a.oldType v⟩ : ↥S)))
      (tileWord enum _ (a.oldLift v))) j.1 j.2)
      (fun j => atNamedRow seed (fun s => Sum.elim (fun k => decide (k=a.code s))
        (productWires _ fun i => (a.deck s (enum i) : Deck _))) j.1 j.2))

/-- Wire encoding of the actual quotient site, with the output depth named
separately so that the positive quotient index can be written as a successor. -/
noncomputable def quotientRow (enum : Fin q ≃ I) (S : Finset (HyperbolicHost I)) {l : ℕ}
    (lev : ℕ) (hl : lev+1=l) (x : SurfaceHost I (lev+1)) : ProductSlots q l ⊕ ↥S → Bool :=
  Sum.elim (productWires l (fun i => hl ▸ productAddress lev x (enum i)))
    (fun t => decide (t.val=relative lev x))

private theorem quotientRow_projection (enum : Fin q ≃ I) (S : Finset (HyperbolicHost I)) {l : ℕ}
    (lev : ℕ) (hl : lev+1=l) (x : HyperbolicHost I) :
    quotientRow enum S lev hl (productProjection (lev+1) x) =
      Sum.elim (tileWord enum l x) (fun t => decide (t.val=normalize x)) := by
  subst l
  rfl

/-- The occupied old and seed rows of a physical placement. This contract
allows arbitrary bits at unused padded site names. -/
structure PlacementReads (enum : Fin q ≃ I) (p : Pattern I D) (S : Finset (HyperbolicHost I))
    {d copies sites seeds lev : ℕ} (home : Fin sites → Fin copies)
    (g : Placement (m := m) N bin perm I (SurfaceHost I (lev+1)))
    (a : PublicPlacement p S N bin perm lev g) (oldSite : N.layout.Site ↪ Fin sites) (seed : A ↪ Fin seeds)
    (z : BatchPorts q p S d copies sites seeds → Bool) : Prop where
  /-- The site's own row and the shared choice bank of its copy. -/
  old : ∀ v, z ∘ oldPin q p S d home (oldSite v) = Sum.elim (fun n => decide (n=a.copyMotion v))
    (siteInput enum S _ _ (a.oldDeck v) (a.oldLift v) (a.oldType v))
  /-- The relative seed bin and the shared seed tile. -/
  bank : ∀ s i, z (.inr (.inr (seed s,i))) = Sum.elim (fun k => decide (k=a.code s))
    (productWires _ fun j => (a.deck s (enum j) : Deck _)) i

omit [Field K] [Fintype A] in
/-- The canonical zero-padded source is one realization of the occupied-row contract. -/
theorem placementInput_reads (enum : Fin q ≃ I) (p : Pattern I D) (S : Finset (HyperbolicHost I))
    (d lev : ℕ) (g : Placement (m := m) N bin perm I (SurfaceHost I (lev+1)))
    (a : PublicPlacement p S N bin perm lev g) {copies sites seeds : ℕ}
    (old : N.layout.Site ↪ Fin sites) (seed : A ↪ Fin seeds) (pick : Fin copies → Fin p.moves)
    (shift : Fin copies → I → gamma 1) (home : Fin sites → Fin copies)
    (hp : ∀ v, pick (home (old v)) = a.copyMotion v) (hs : ∀ v, shift (home (old v)) = a.oldDeck v) :
    PlacementReads N bin perm enum p S home g a old seed
      (placementInput N bin perm enum p S d lev g a old seed pick shift) := by
  constructor
  · intro v
    funext j
    rcases j with j | j | j | j <;>
      simp only [placementInput,oldPin,Function.comp_apply,Sum.elim_inl,Sum.elim_inr,
        siteInput,rowInput,tileWord,hp,hs,atNamedRow_eval]
  · intro s i
    simp [placementInput,atNamedRow_eval]

set_option maxHeartbeats 1400000 in
/-- Every selected histogram has the same site-row circuit. Its answer at
each stable physical site number is the tile and relative position of that
specific retained site, terminal or bank site in the actual sewn placement. -/
theorem BatchRows.placement_rows_of_reads (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) {d copies sites seeds : ℕ} (home : Fin sites → Fin copies)
    {f : Frame (BatchPorts q p S d copies sites seeds) (Fin (StaticRows.siteCapacity e sites seeds) ×
      (ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)))} (batch : BatchRows enum p e S d home f)
    (lev : ℕ) (hl : lev+1=d+2*p.depth) (g : Placement (m := m) N bin perm I (SurfaceHost I (lev+1)))
    (a : PublicPlacement p S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (seed : A ↪ Fin seeds)
    (z : BatchPorts q p S d copies sites seeds → Bool)
    (reads : PlacementReads N bin perm enum p S home g a old seed z)
    (positive : N.layout.Edge → Bool) (counts : Counts e N bin perm)
    (v : (physical N bin perm e positive counts).Site) (j : ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)) :
    f.eval z
      (StaticRows.siteRows e N old seed v,j) =
      quotientRow enum (p.nextSites e S) lev hl (g.postSites N bin perm e positive counts v) j := by
  rcases v with v | ⟨s,v⟩
  · change N.layout.Site at v
    change f.eval z (siteOrdinal e sites seeds (.inl (old v)),j) =
      quotientRow enum (p.nextSites e S) lev hl (g.old v) j
    rw [batch.old z _ _ _ _ _ (reads.old v) j,a.moved v,quotientRow_projection]
    rcases j with j | j
    · rfl
    · apply Bool.eq_iff_iff.mpr
      simp only [Sum.elim_inr,decide_eq_true_eq,Subtype.ext_iff,movedIndex,moved]
  · change BankSite e at v
    change f.eval z (siteOrdinal e sites seeds (.inr (seed s,(v : BankSite e))),j) =
      quotientRow enum (p.nextSites e S) lev hl (g.project s ((g.chart s).atSite
        ((e.profile (SeedIntervals.blocks N.layout bin perm m s) (counts s).val).position v))) j
    rw [batch.bank z (seed s) v (a.code s) (a.deck s) (reads.bank s) j,a.projects,quotientRow_projection,a.chartEq,
      profile_position e _ _ v]
    rcases j with j | j
    · rfl
    · apply Bool.eq_iff_iff.mpr
      simp only [Sum.elim_inr,decide_eq_true_eq,Subtype.ext_iff,bankIndex,bankPoint,normalize_translate]

set_option maxHeartbeats 1400000 in
/-- Every selected histogram has the same site-row circuit. Its answer at
each stable physical site number is the tile and relative position of that
specific retained site, terminal or bank site in the actual sewn placement. -/
theorem BatchRows.placement_rows (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) {d copies sites seeds : ℕ} (home : Fin sites → Fin copies)
    {f : Frame (BatchPorts q p S d copies sites seeds) (Fin (StaticRows.siteCapacity e sites seeds) ×
      (ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)))} (batch : BatchRows enum p e S d home f)
    (lev : ℕ) (hl : lev+1=d+2*p.depth) (g : Placement (m := m) N bin perm I (SurfaceHost I (lev+1)))
    (a : PublicPlacement p S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (seed : A ↪ Fin seeds)
    (pick : Fin copies → Fin p.moves) (shift : Fin copies → I → gamma 1)
    (hp : ∀ v, pick (home (old v)) = a.copyMotion v) (hs : ∀ v, shift (home (old v)) = a.oldDeck v)
    (positive : N.layout.Edge → Bool) (counts : Counts e N bin perm)
    (v : (physical N bin perm e positive counts).Site) (j : ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)) :
    f.eval (placementInput N bin perm enum p S d lev g a old seed pick shift)
      (StaticRows.siteRows e N old seed v,j) =
      quotientRow enum (p.nextSites e S) lev hl (g.postSites N bin perm e positive counts v) j := by
  apply batch.placement_rows_of_reads N bin perm enum p e S home lev hl g a old seed _
  exact placementInput_reads N bin perm enum p S d lev g a old seed pick shift home hp hs


end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicSegment

/-!
# Reading an oriented segment from its two public endpoint records

A single congruence level distinguishes all integral endpoint displacements in
the finite catalog. The two normalized site tags and the quotient of the low
tile addresses therefore identify a jointly lifted, distance-realizing segment.
This permits the geometric labels to be recovered after cables have been split
and sewn, when the stored records give only ordered site identifiers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Epoch Catalog PreparedBins PackMotions
open scoped Classical

variable {I : Type*} [Fintype I]

/-- Integral name of the tile containing a lifted point. -/
noncomputable def origin (x : HyperbolicHost I) : I → gamma 1 := (toTile x)⁻¹

/-- The integral tile displacement of the destination relative to the source. -/
noncomputable def displacement (s : SegmentType I) : I → gamma 1 :=
  (origin s.ends.1)⁻¹ * origin s.ends.2

omit [Fintype I] in
private theorem translate_comp (a b : I → gamma 1) (x : HyperbolicHost I) :
    translatePoint a (translatePoint b x) = translatePoint (a*b) x := by
  ext1 i
  change gammaSL 1 (a i) • (gammaSL 1 (b i) • x i) = gammaSL 1 (a i * b i) • x i
  rw [map_mul,mul_smul]

omit [Fintype I] in
private theorem origin_normalize (x : HyperbolicHost I) : translatePoint (origin x) (normalize x) = x := by
  ext1 i
  change gammaSL 1 ((toTile x i)⁻¹) • (gammaSL 1 (toTile x i) • x i) = x i
  rw [map_inv,inv_smul_smul]

/-- A fixed low residue determines every integral displacement in any given finite
table, including simultaneous displacement in all product factors. -/
theorem exists_separating_level {T : Type*} [Finite T] (v : T → I → gamma 1) :
    ∃ k, ∀ t u, (∀ i, (v t i : Deck k) = (v u i : Deck k)) → v t = v u := by
  let matrix (z : (T × T) × I) : Mat := split ((v z.1.1 z.2)⁻¹ * v z.1.2 z.2).val.val
  obtain ⟨k,hk⟩ := eventually_identity_on_compact (Set.finite_range matrix).isCompact
  refine ⟨k,fun t u h => funext fun i => ?_⟩
  let w := (v t i)⁻¹ * v u i
  have hw : (w : Deck k) = 1 := by
    change (↑((v t i)⁻¹ * v u i) : Deck k) = 1
    rw [QuotientGroup.mk_mul,QuotientGroup.mk_inv,h i,inv_mul_cancel]
  have hmem : w ∈ (gamma k).subgroupOf (gamma 1) := (QuotientGroup.eq_one_iff w).mp hw
  have he := hk k le_rfl ⟨w.val,hmem⟩ (Set.mem_range_self (f := matrix) ((t,u),i))
  exact inv_mul_eq_one.mp (Subtype.ext he : w = 1)

/-- The fixed low-level table key of an oriented catalog segment. -/
noncomputable def key (k : ℕ) (s : SegmentType I) :
    HyperbolicHost I × HyperbolicHost I × (I → Deck k) :=
  (normalize s.ends.1,normalize s.ends.2,fun i => (displacement s i : Deck k))

/-- Key computed on the public records of a source and a destination site. -/
noncomputable def endpointKey {k d : ℕ} (hk : k ≤ d+1) (x y : SurfaceHost I (d+1)) :
    HyperbolicHost I × HyperbolicHost I × (I → Deck k) :=
  (relative d x,relative d y,fun i => deckReduction hk ((productAddress d x i)⁻¹ * productAddress d y i))

omit [Fintype I] in
private theorem reduced_origin (d : ℕ) (x : HyperbolicHost I) :
    productAddress d (productProjection (d+1) x) = reduceMove d (origin x) := rfl

/-- A real shortest segment has the key read from its endpoints, for every low window. -/
theorem key_of_realizes {k d : ℕ} (hk : k ≤ d+1) {x y : SurfaceHost I (d+1)}
    {s : SegmentType I} (h : Realizes x y s.ends) : key k s = endpointKey hk x y := by
  rcases h with ⟨a,rfl,rfl,_⟩
  apply Prod.ext
  · simp [key,endpointKey,relative_projection,normalize_translate]
  apply Prod.ext
  · simp [key,endpointKey,relative_projection,normalize_translate]
  funext i
  change (displacement s i : Deck k) = deckReduction hk (_⁻¹ * _)
  rw [productAddress_translate,productAddress_translate,reduced_origin,reduced_origin]
  simp only [Pi.mul_apply]
  rw [show ((reduceMove d a i * reduceMove d (origin s.ends.1) i)⁻¹ *
    (reduceMove d a i * reduceMove d (origin s.ends.2) i)) =
    (reduceMove d (origin s.ends.1) i)⁻¹ * reduceMove d (origin s.ends.2) i by group]
  change (↑((origin s.ends.1 i)⁻¹ * origin s.ends.2 i) : Deck k) =
    deckReduction hk ((↑(origin s.ends.1 i) : Deck (d+1))⁻¹ * ↑(origin s.ends.2 i))
  rw [map_mul,map_inv,QuotientGroup.mk_mul,QuotientGroup.mk_inv]
  rfl

/-- Segments with the same full normalized endpoint data differ only by one
integral translation. Their orientation and length agree. -/
private theorem congruent_ends {s t : SegmentType I}
    (hl : normalize s.ends.1 = normalize t.ends.1) (hr : normalize s.ends.2 = normalize t.ends.2)
    (hm : displacement s = displacement t) :
    let b := origin t.ends.1 * (origin s.ends.1)⁻¹
    translatePoint b s.ends.1 = t.ends.1 ∧ translatePoint b s.ends.2 = t.ends.2 := by
  let b := origin t.ends.1 * (origin s.ends.1)⁻¹
  change translatePoint b s.ends.1 = t.ends.1 ∧ translatePoint b s.ends.2 = t.ends.2
  have ends {x y : HyperbolicHost I} (hn : normalize x = normalize y)
      (ha : b * origin x = origin y) : translatePoint b x = y := by
    calc
      _ = translatePoint b (translatePoint (origin x) (normalize x)) := by rw [origin_normalize]
      _ = translatePoint (origin y) (normalize y) := by rw [translate_comp,ha,hn]
      _ = y := origin_normalize y
  refine ⟨ends hl (by simp [b,mul_assoc]),ends hr ?_⟩
  change origin t.ends.1 * (origin s.ends.1)⁻¹ * origin s.ends.2 = origin t.ends.2
  rw [mul_assoc,show (origin s.ends.1)⁻¹ * origin s.ends.2 = displacement t from hm]
  simp [displacement]

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- Finite table entry at a normalized endpoint and low-displacement key. -/
noncomputable def lookup (k : ℕ) (u : HyperbolicHost (Cube D) × HyperbolicHost (Cube D) ×
    (Cube D → Deck k)) : Option B.types :=
  if hm : ∃ s : B.types, key k s.val = u then some hm.choose else none

private theorem lookup_correct_of_separates (k : ℕ)
    (hk : ∀ t u : B.types, (∀ i, (displacement t.val i : Deck k) = (displacement u.val i : Deck k)) →
      displacement t.val = displacement u.val) {d : ℕ} (hkd : k ≤ d+1) (x y : SurfaceHost (Cube D) (d+1))
    (hx : relative d x ∈ S) (hy : relative d y ∈ S) (hne : x ≠ y) (hlen : dist x y ≤ 2*h) :
    ∃ t : B.types, lookup B k (endpointKey hkd x y) = some t ∧ Realizes x y t.val.ends := by
  obtain ⟨v,hv,hr⟩ := B.represents d x y hx hy hne hlen
  let t : B.types := ⟨v,hv⟩
  have kt : key k t.val = endpointKey hkd x y := key_of_realizes hkd hr
  have found : ∃ s : B.types, key k s.val = endpointKey hkd x y := ⟨t,kt⟩
  let s := found.choose
  have eq : key k s.val = key k t.val := found.choose_spec.trans kt.symm
  have hm := hk s t fun i => congrFun (congrArg (fun z => z.2.2) eq) i
  obtain ⟨hl,hd⟩ := congruent_ends (congrArg Prod.fst eq) (congrArg (fun z => z.2.1) eq) hm
  let b := origin t.val.ends.1 * (origin s.val.ends.1)⁻¹
  obtain ⟨a,ha,he,hlen⟩ := hr
  refine ⟨s,by simp [lookup,found,s],a*b,?_,?_,?_⟩
  · rw [← translate_comp,hl]; exact ha
  · rw [← translate_comp,hd]; exact he
  · exact ((translatePoint_isometry b).dist_eq _ _).symm.trans (by rw [hl,hd]; exact hlen)

/-- The same distinguishing window recognizes coincident endpoints and recovers
joint lifts of all positive-length short cables. Identity is included as an extra
candidate in the finite separation argument, even for an empty segment catalog. -/
theorem exists_total_lookup_level :
    ∃ k, ∀ {d : ℕ} (hk : k ≤ d+1),
      (∀ x : SurfaceHost (Cube D) (d+1), lookup B k (endpointKey hk x x) = none) ∧
      ∀ x y : SurfaceHost (Cube D) (d+1), relative d x ∈ S → relative d y ∈ S →
        x ≠ y → dist x y ≤ 2*h → ∃ t : B.types,
        lookup B k (endpointKey hk x y) = some t ∧ Realizes x y t.val.ends := by
  let move : Option B.types → Cube D → gamma 1 := fun t => t.elim 1 fun u => displacement u.val
  obtain ⟨k,sep⟩ := exists_separating_level move
  refine ⟨k,fun {d} hk => ⟨?_,lookup_correct_of_separates B k (fun t u => sep (some t) (some u)) hk⟩⟩
  intro x
  have empty : ¬ ∃ s : B.types, key k s.val = endpointKey hk x x := by
    rintro ⟨s,he⟩
    have hn : normalize s.val.ends.1 = normalize s.val.ends.2 :=
      (congrArg Prod.fst he).trans (congrArg (fun z => z.2.1) he).symm
    have hd : displacement s.val = 1 := sep (some s) none fun i => by
      simpa [move,key,endpointKey] using congrFun (congrArg (fun z => z.2.2) he) i
    have hi : origin s.val.ends.1 = origin s.val.ends.2 := inv_mul_eq_one.mp hd
    have hab : s.val.ends.1 = s.val.ends.2 := by
      calc
        _ = translatePoint (origin s.val.ends.1) (normalize s.val.ends.1) := (origin_normalize _).symm
        _ = translatePoint (origin s.val.ends.2) (normalize s.val.ends.2) := by rw [hi,hn]
        _ = _ := origin_normalize _
    have hz := s.val.dist_ends
    rw [hab,dist_self] at hz
    linarith [s.val.positive]
  simp [lookup,empty]

/-- Reading just two endpoint records recovers an actual joint lift of every
active cable at every depth above the single finite distinguishing window. -/
theorem exists_lookup_level :
    ∃ k, ∀ {d : ℕ} (hk : k ≤ d+1) (x y : SurfaceHost (Cube D) (d+1)),
      relative d x ∈ S → relative d y ∈ S → x ≠ y → dist x y ≤ 2*h →
      ∃ t : B.types, lookup B k (endpointKey hk x y) = some t ∧ Realizes x y t.val.ends := by
  obtain ⟨k,hk⟩ := exists_total_lookup_level B
  exact ⟨k,fun h => (hk h).2⟩

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewVolume

/-! # Record and wire costs of exterior interval sewing

A shared cable contributes one descriptor at each of its two actual ends.
Expanded weights also charge the whole width at each end. Sewing leaves
the old local boxes, cables, histories, and their payloads in place.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Finset
open scoped Classical

variable {D : ℕ} {P Free Cable : Type} [Fintype Cable] {width : Cable → ℕ}
variable {N : Network D P (fun _ => 1)} (B : Bundle N Free Cable width)

/-- The cost of the stored site histories and internal network before charging external ports. -/
noncomputable def boxCableRecords {P : Type} {bits : P → ℕ} (G : Network D P bits) (expanded : Bool)
    (prior payload : G.Site → ℕ) (test : G.Site → Prop) : ℕ :=
  testedWidth (fun v => boxCost expanded (prior v) (payload v)) test +
    testedWidth (fun e => recordCost expanded (G.width e)) (fun e => test (G.src e)) +
    testedWidth (fun e => recordCost expanded (G.width e)) (fun e => test (G.dst e))

/-- The cost at the two ends of all the new exterior intervals. -/
noncomputable def Bundle.endRecords (expanded : Bool) (test : N.Site → Prop) : ℕ :=
  testedWidth (fun x : Bool × Cable => recordCost expanded (width x.2))
    (fun x => test (B.endpoint x.2 x.1))

/-- Exact public or expanded cost at the selected sites after sewing. -/
theorem Bundle.localRecords_layout [Fintype Free] (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : N.Site → Prop) :
    localRecords B.layout expanded prior payload test =
      boxCableRecords N expanded prior payload test +
        testedWidth (fun _ : Free => recordCost expanded 1) (fun f => test (N.attach (B.ports (.inl f)))) +
        B.endRecords expanded test := by
  let w := fun c => recordCost expanded (width c)
  have endSum : ∀ s : Bool, testedWidth (fun e => recordCost expanded (B.layout.width e))
      (fun e => test ((if s then B.layout.dst else B.layout.src) e)) =
      testedWidth (fun e => recordCost expanded (N.width e)) (fun e => test ((if s then N.dst else N.src) e)) +
      testedWidth w (fun c => test (B.endpoint c s)) := by
    intro s
    cases s <;> unfold testedWidth <;>
      change (∑ e : N.Edge ⊕ Cable, _) = _ <;>
      rw [Fintype.sum_sum_type] <;> rfl
  have hw : B.endRecords expanded test =
      testedWidth w (fun c => test (B.endpoint c true)) + testedWidth w (fun c => test (B.endpoint c false)) := by
    unfold Bundle.endRecords testedWidth
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
  unfold localRecords boxCableRecords
  have hs := endSum false
  have hd := endSum true
  simp only [Bool.false_eq_true,ite_false,ite_true] at hs hd
  rw [hs,hd,hw]
  change testedWidth _ test + (_ + _) + (_ + _) + testedWidth (fun _ : Free => recordCost expanded 1) _ =
    testedWidth _ test + _ + _ + testedWidth (fun _ : Free => recordCost expanded 1) _ + (_ + _)
  ac_rfl

/-- The fine one-bit port presentation charges each bit of a linked interval at both
ends. Free inputs keep their separate records in this presentation. -/
theorem Bundle.fine_records [Fintype Free] [Fintype P] (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : N.Site → Prop) :
    localRecords N expanded prior payload test =
      boxCableRecords N expanded prior payload test +
        testedWidth (fun _ : Free => recordCost expanded 1) (fun f => test (N.attach (B.ports (.inl f)))) +
        testedWidth (fun x : Bool × Cable => width x.2 * recordCost expanded 1)
          (fun x => test (B.endpoint x.2 x.1)) := by
  have hp : (∑ p : P, if test (N.attach p) then recordCost expanded 1 else 0) =
      ∑ z, if test (N.attach (B.ports z)) then recordCost expanded 1 else 0 := by
    symm
    apply Fintype.sum_equiv B.ports
    intro _; rfl
  unfold localRecords boxCableRecords testedWidth
  rw [hp]
  have single (s : Bool) (c : Cable) :
      (∑ _ : Fin (width c), if test (B.endpoint c s) then recordCost expanded 1 else 0) =
        if test (B.endpoint c s) then width c * recordCost expanded 1 else 0 := by
    by_cases h : test (B.endpoint c s) <;> simp [h]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sigma,B.atEnd,single,Nat.add_assoc]

/-- Grouping nonempty exterior intervals can only lower public and expanded record costs. -/
theorem Bundle.localRecords_le_fine [Fintype Free] [Fintype P] (pos : ∀ c, 0 < width c)
    (expanded : Bool) (prior payload : N.Site → ℕ) (test : N.Site → Prop) :
    localRecords B.layout expanded prior payload test ≤ localRecords N expanded prior payload test := by
  rw [B.localRecords_layout,B.fine_records]
  apply Nat.add_le_add_left
  unfold Bundle.endRecords testedWidth
  apply sum_le_sum
  intro x _
  by_cases h : test (B.endpoint x.2 x.1)
  · simp only [h,ite_true]
    have := pos x.2
    cases expanded <;> simp [recordCost] <;> omega
  · simp [h]

/-- Total number of vertices and bit wires, including all open bit positions. -/
noncomputable def wireVolume {P : Type} [Fintype P] {bits : P → ℕ} (G : Network D P bits) : ℕ :=
  Fintype.card G.Site + (∑ e, G.width e) + ∑ p, bits p

/-- One closed bit wire replaces two open bit wires at unchanged vertices. -/
theorem Bundle.volume_layout [Fintype P] [Fintype Free] :
    wireVolume B.layout + ∑ c, width c = wireVolume N := by
  have h := Fintype.card_congr B.ports
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_sigma,Fintype.card_fin] at h
  change Fintype.card N.Site + (∑ e : N.Edge ⊕ Cable, Sum.elim N.width width e) +
    (∑ _ : Free, (1 : ℕ)) + (∑ c, width c) = Fintype.card N.Site + (∑ e, N.width e) + ∑ _ : P, (1 : ℕ)
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,nsmul_eq_mul,mul_one]
  simp only [Nat.cast_id] at *
  omega

/-- Width carried by cables whose endpoints have different cell addresses. -/
noncomputable def intercellWidth {P : Type} {bits : P → ℕ} {C : Type*} (G : Network D P bits)
    (cell : G.Site → C) : ℕ := testedWidth G.width (fun e => cell (G.src e) ≠ cell (G.dst e))

/-- Co-located exterior wires need no intercell communication. -/
theorem Bundle.intercell_layout {C : Type*} (cell : N.Site → C) :
    intercellWidth B.layout cell = intercellWidth N cell +
      testedWidth width (fun c => cell (B.endpoint c false) ≠ cell (B.endpoint c true)) := by
  unfold intercellWidth testedWidth
  change (∑ e : N.Edge ⊕ Cable, _) = _
  rw [Fintype.sum_sum_type]
  rfl

/-- Moving or merging cells can charge at most the sum of all exterior cable widths
in addition to the actual surviving internal intercell width. -/
theorem Bundle.intercell_le {C : Type*} (cell : N.Site → C) :
    intercellWidth B.layout cell ≤ intercellWidth N cell + ∑ c, width c := by
  rw [B.intercell_layout]
  apply Nat.add_le_add_left
  exact sum_le_sum fun c _ => by split <;> simp_all

/-- Every bit of every paired field contributes to the global exterior width exactly once. -/
theorem sum_pieceWidth {F : Type} [Fintype F] (start : F → Bool → ℕ) (g link : ℕ) :
    ∑ c : Pieces start g link, pieceWidth start g c = Fintype.card F * link := by
  simpa only [Fintype.card_sigma,Fintype.card_fin,Fintype.card_prod] using
    Fintype.card_congr (pieceBits (link := link) start g)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAMRealization

/-!
# The staged native residue-entry routine over the ground field

Choose an interpolation extension and its one bounded circuit before the pin
pair and all monomial multiplicities. The physical input then consists of
delivered literal bits, the two independent pin intervals and the unsigned
tally interval. No polynomial evaluator or shared-memory circuit frame is
assumed as a primitive.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM RoutingISA ResidueEntryInput ResiduePins ResidueBox ResidueIndex ResidueFourier
open ResidueEntryBudget Diagonal
open scoped BigOperators Classical

variable {w h pin tally p m D k : ℕ} {J Q G : Type*} [Fintype J] [Fintype Q] [Fintype G]

/-- For the same named query, packing the delivered literals and gathering
each input wire produces precisely the native cardinal obtained with the
already-initialized operands. -/
theorem staged_typed_card (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (mem : Memory w) (base start dense : ℕ) (src : Fin (Fintype.card Q) → ℕ)
    (C : BooleanTranscript.Circuit (Fin (Fintype.card (Q ⊕ G))) k) (x : Q → Bool)
    (L : Layout base start dense src (Fintype.card G) k w) (hpub : (pub 0).val+30 < 2^w)
    (hframe : packFrame pub mem dense start (6+3*k+Fintype.card Q))
    (hbits : DiagonalTallyBits.WordsAt mem dense
      ((payload w base start (typedCircuit Q G C) src).map BurstRAM.wordBits))
    (hsrc : ∀ i, mem (src i) = wordBit w (number x i)) :
    Nat.card (StagedPaths pub mac s mem) = Nat.card (typedPaths pub mac base (start+6) C x s mem) := by
  let T := typedCircuit Q G C
  let x' := number x
  have hv := L.valuation
  have hp := L.packed
  have fit : (frame base (start+6) T).fits w := ⟨hv.trans (Nat.le_add_right _ _),by
    change start+6+3*k < _; omega⟩
  have hw := staged_count pub mac s mem base start dense src T x' L hpub hframe hbits hsrc
  have hc := native_count pub mac base (start+6) T x'
    (initialBank s (frame base (start+6) T)) (initialMemory mem base (start+6) T x') fit
    (initialBank_loaded ..) (initialMemory_query _ _ _ _ _ (by unfold gateBase at hv; omega))
    (initialMemory_advice mem base (start+6) T x')
  exact_mod_cast hw.trans hc.symm

variable {E ι : Type*} [Fintype ι] [Field E] [Fact p.Prime] [Algebra (ZMod p) E]

/-- The actual native code, executed on physical sources, realizes one
padded matrix entry for all monomial indices and all initial scratch. -/
def StagedEntries (G : Type*) [Fintype G] (BE : Module.Basis (Fin D) (ZMod p) E)
    (q H : ℕ) (hq : 0 < q) (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin)
    (g : ι → MvPolynomial (Option (Fin h)) E) (gadgets : J → E) (m tally : ℕ)
    (C : BooleanTranscript.Circuit (Fin (Fintype.card (Board.Physical h pin tally J ⊕ G))) k) : Prop :=
  let P := Board.Physical h pin tally J
  let codec := boxPinCodec h hβ hH
  ∀ (W : ℕ) (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (s : Bank W) (mem : Memory W)
    (base start dense row col tallies : ℕ),
    let src : Fin (Fintype.card P) → ℕ := sourceAddress row col tallies ∘ (Fintype.equivFin P).symm
    Layout base start dense src (Fintype.card G) k W → (pub 0).val+30 < 2^W →
    packFrame pub mem dense start (6+3*k+Fintype.card P) →
    DiagonalTallyBits.WordsAt mem dense ((payload W base start (typedCircuit P G C) src).map BurstRAM.wordBits) →
    ∀ (r c : Fin ((h+2)*pin) → Bool) (μ : Fin h →₀ ℕ) (δ : J → ℕ),
      (∀ j, mem (row+j.val) = wordBit W (r j)) → (∀ j, mem (col+j.val) = wordBit W (c j)) →
      (∀ (i : Fin h) (j : Fin tally), mem (tallies+i.val*tally+j.val) = wordBit W ((μ i).testBit j.val)) →
      (∀ (l : J) (j : Fin tally), mem (tallies+(h+(Fintype.equivFin J l).val)*tally+j.val) =
        wordBit W ((δ l).testBit j.val)) →
      Fits H (parameterShift μ) → (∀ i, μ i < 2^tally) → (∀ l, δ l < 2^m) → (∀ l, δ l < 2^tally) →
      (Nat.card (StagedPaths pub mac s mem) : ZMod p) =
        (codec.decode r).elim 0 fun i => (codec.decode c).elim 0 fun j =>
          weights BE H q hq g (.id E) (parameterShift μ) (∏ l, gadgets l ^ δ l) i j

set_option maxHeartbeats 2000000 in
/-- Full §10.2–11 matrix-entry realization from the ground-field equations.
The interpolation extension is constructed, the exponents and basis bits are
bounded, and the emitted native reader handles all fields of its query. -/
theorem exists_staged_over_base [Fintype E] [CharP E p]
    (BE : Module.Basis (Fin D) (ZMod p) E) (q H s m tally : ℕ) (hq : 0 < q)
    (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin) (g : ι → MvPolynomial (Option (Fin h)) E)
    (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    let width := (q-1) * ∑ t, (g t).totalDegree
    let idx := workWidth q H width
    let b := Nat.clog 2 p
    let w := b+1
    let h' := Fintype.card (Option (Fin h))
    ∃ N ≤ Fintype.card E * (width+1), width < N-1 ∧
      ∃ d, D ≤ Nat.clog 2 N ∧ d ≤ Nat.clog 2 N ∧ p ≤ N ∧
      ∃ k ≤ boardBudget h idx D m pin (Fintype.card (Input (Fin h) idx D J m d w b))
        (jointBudget h' idx D d w (Fintype.card J) m
          (gadgetBudget (Fintype.card ι) h' s (q-1).size (N-1-1).size idx (Fintype.card J) m)),
      ∃ C, StagedEntries (Guess (Fin h) d w b) BE q H hq hβ hH g gadgets m tally (k := k) C := by
  intro width idx b w h'
  obtain ⟨K,hK,hfin,hAlg,φ,d,BK,hfield,hcard,hD,hd,hpN⟩ := ResidueEntryVerifier.exists_bounded_grid_basis p BE width
  let N := Fintype.card K
  have hs : Fintype.card Kˣ = N-1 := Fintype.card_units K
  have hp : p < 2^w := (ResidueEntryField.dimensions_le BK (Nat.le_pow_clog Nat.one_lt_two N)).2.2
  obtain ⟨k,hk,C,native⟩ := exists_physical_entry (tally := tally) (m := m) (idx := idx) BE BK φ hp q H width s
    hq hβ hH (workWidth_fit q H width) g rfl hfield hg gadgets
  refine ⟨N,hcard,hs ▸ hfield,d,hD,hd,hpN,k,?_,C,?_⟩
  · rw [← hs]; exact hk
  intro W pub mac state mem base start dense row col tallies src L hpub hframe hbits r c μ δ hr hc hm hdg hμ hu hδ hδt
  let raw := Board.physicalInput (tally := tally) r c μ δ
  have hsrc := sourceAddress_value mem row col tallies r c μ δ hr hc hm hdg
  have cc := staged_typed_card pub mac state mem base start dense src C raw L hpub hframe hbits hsrc
  rw [cc]
  exact native W pub mac base (start+6) state mem (L.valuation.trans (Nat.le_add_right _ _))
    (by have := L.packed; omega) r c μ δ hμ hu hδ hδt

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometrySiteWords

/-! # Public site and cell words in their stable geometry order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
open CellSparse.Packet.Source (Box Part boxPart plan)

variable {C : ℕ} {S Orig : Type}

/-- Annotate each public word by its cell owner before stable geometry sorting. -/
def tag (c : Fin C) (xs : List ℕ) : List (Fin C × ℕ) := xs.map (Prod.mk c)

/-- Extract one cell's public words, preserving raw ordinal order. -/
def select (c : Fin C) (rows : List (Fin C × ℕ)) : List ℕ :=
  rows.filterMap fun r => if r.1 = c then some r.2 else none

@[simp] theorem select_append (c : Fin C) (xs ys : List (Fin C × ℕ)) :
    select c (xs++ys) = select c xs ++ select c ys := List.filterMap_append

@[simp] theorem select_tag (c a : Fin C) (xs : List ℕ) :
    select c (tag a xs) = if a=c then xs else [] := by
  induction xs with
  | nil => simp [select,tag]
  | cons x xs ih =>
    by_cases h : a=c <;> simp [select,tag,h] at ih ⊢

/-- One list of consecutive geometry words per site, assigned to its selected cell. -/
def siteRows (owner : S → Fin C) (emit : S → List ℕ) (sites : List S) : List (Fin C × ℕ) :=
  sites.flatMap fun s => tag (owner s) (emit s)

/-- Keep exactly the sites of this cell in their original order. -/
def owned (c : Fin C) (owner : S → Fin C) (sites : List S) := sites.filter fun s => decide (owner s = c)

/-- Filtering the native geometry source restricts the underlying site list. -/
theorem select_sites (c : Fin C) (owner : S → Fin C) (emit : S → List ℕ) (sites : List S) :
    select c (siteRows owner emit sites) = (owned c owner sites).flatMap emit := by
  induction sites with
  | nil => rfl
  | cons s sites ih =>
    change select c (tag (owner s) (emit s) ++ siteRows owner emit sites) = _
    rw [select_append,select_tag,ih]
    by_cases hs : owner s = c <;> simp [owned,hs]

/-- One public field sequence per geometric cell. -/
def cellRows (emit : Fin C → List ℕ) := siteRows id emit (List.finRange C)

private theorem filter_one (c : Fin C) (xs : List (Fin C)) (nodup : xs.Nodup) :
    owned c id xs = if c ∈ xs then [c] else [] := by
  induction xs with
  | nil => simp [owned]
  | cons a xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nodup
    have tail := ih rest
    simp only [owned,id_eq] at tail ⊢
    by_cases same : a=c
    · subst a; simp [tail,fresh]
    · simp [same,Ne.symm same,tail]

/-- The public section for a named cell occurs exactly once. -/
theorem select_cells (c : Fin C) (emit : Fin C → List ℕ) :
    select c (cellRows emit) = emit c := by
  rw [cellRows,select_sites,filter_one _ _ (List.nodup_finRange C)]
  simp

/-- A public known box contributes its factor count and compact factors. Opaque
original boxes contribute a private delivery descriptor and zero public words. -/
def boxWords (boxes : List (Box Orig)) : List ℕ :=
  (boxes.map boxPart).flatMap CellSparse.Packet.Source.Part.publicBuffer

private theorem boxWords_append (xs ys : List (Box Orig)) :
    boxWords (xs++ys) = boxWords xs ++ boxWords ys := by simp [boxWords]

private theorem boxWords_flatMap (box : S → List (Box Orig)) (xs : List S) :
    boxWords (xs.flatMap box) = xs.flatMap fun s => boxWords (box s) := by
  induction xs with
  | nil => rfl
  | cons s xs ih => simp only [List.flatMap_cons,boxWords_append,ih]

/-- The stable public streams are emitted by cell headers, original-site boxes,
cell row counts, original-site records and cell reports, in this order. -/
structure Directory (S Orig : Type) (C : ℕ) where
  /-- Original sites in the geometry source order. -/
  sites : List S
  /-- Current cell of each original site. -/
  owner : S → Fin C
  /-- Known public boxes and delivered opaque boxes at the site. -/
  boxes : S → List (Box Orig)
  /-- Compact public row records emitted by the site. -/
  rows : S → List Record
  /-- Private assignment bank length of each cell. -/
  privateWires : Fin C → ℕ
  /-- Multiplicity address vectors reported by each cell. -/
  reports : Fin C → List (List ℕ)

/-- Merged box ordinal list for the selected cell. -/
def Directory.cellBoxes (D : Directory S Orig C) (c : Fin C) :=
  (owned c D.owner D.sites).flatMap D.boxes

/-- Merged row list, in exactly the original geometry site order. -/
def Directory.cellRecords (D : Directory S Orig C) (c : Fin C) :=
  (owned c D.owner D.sites).flatMap D.rows

/-- Two scalar header words per cell. -/
def Directory.headers (D : Directory S Orig C) :=
  cellRows fun c => [D.privateWires c,(D.cellBoxes c).length]

/-- Public portion of the original box records. -/
def Directory.boxRows (D : Directory S Orig C) :=
  siteRows D.owner (fun s => boxWords (D.boxes s)) D.sites

/-- The leading count for each merged cell record list. -/
def Directory.counts (D : Directory S Orig C) :=
  cellRows fun c => [(D.cellRecords c).length]

/-- Actual per-site sparse row words, with no repeated merged-list count. -/
def Directory.recordRows (D : Directory S Orig C) :=
  siteRows D.owner (fun s => (D.rows s).flatMap record) D.sites

/-- Cell report count followed by the public report address vectors. -/
def Directory.reportRows (D : Directory S Orig C) :=
  cellRows fun c => fieldList vector (D.reports c)

/-- Public geometry word payload in fixed raw ordinal order. -/
def Directory.words (D : Directory S Orig C) :=
  D.headers ++ D.boxRows ++ D.counts ++ D.recordRows ++ D.reportRows

/-- Stable sorting by cell extracts exactly the natural-word input of the canonical
sparse packet, including its merged lengths, without any private site table. -/
theorem Directory.select_words (D : Directory S Orig C) (c : Fin C) :
    select c D.words = (plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c)
      (D.reports c)).flatMap CellSparse.Packet.Source.Part.publicBuffer := by
  simp only [Directory.words,Directory.headers,Directory.boxRows,Directory.counts,Directory.recordRows,
    Directory.reportRows,select_append,select_cells,select_sites,plan,List.flatMap_cons,List.flatMap_append,
    List.flatMap_nil,List.append_nil,CellSparse.Packet.Source.Part.publicBuffer]
  change [_,_] ++ _ ++ [_] ++ _ ++ _ = [_,_] ++ (boxWords _ ++ _)
  rw [Directory.cellBoxes,boxWords_flatMap]
  simp [Directory.cellRecords,List.flatMap_assoc,fieldList]

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketEncodeRecord

/-! # One physical source load and one complete generator record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketEncode

open VPVNP.BurstRAM RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Observable effect of consuming a number of source words and emitting their digits. -/
structure Effect (start : NatState) (count : ℕ) (bits : List Bool) (finish : NatState) : Prop where
  /-- Scratch and cursor registers alone can change. -/
  fixed : Fixed start.reg finish.reg
  /-- Number of source words consumed. -/
  source : finish.reg 14 = start.reg 14 + count
  /-- Output cursor after the encoded digits. -/
  destination : finish.reg 20 = start.reg 20 + bits.length
  /-- Full output memory image. -/
  memory : finish.mem = putDigits start.mem (start.reg 20) bits

/-- Word consumption and digit writes compose in their chronological order. -/
theorem Effect.append {s t z : NatState} {a b : ℕ} {xs ys : List Bool}
    (f : Effect s a xs t) (g : Effect t b ys z) : Effect s (a+b) (xs++ys) z :=
  ⟨f.fixed.trans g.fixed, by rw [g.source,f.source,Nat.add_assoc],
    by rw [g.destination,f.destination,List.length_append,Nat.add_assoc],
    by rw [putDigits_append, ← f.memory, ← f.destination, g.memory]⟩

/-- Writing a bit does not consume a source word. -/
theorem Written.effect {s t : NatState} {xs : List Bool} (h : Written s xs t) : Effect s 0 xs t :=
  ⟨fun j _ _ _ d => h.regs j d, (h.regs 14 (by decide)).trans (Nat.add_zero _).symm,
    h.cursor,h.mem⟩

private theorem load_run (s : Bank w) (m : Memory w) (a : ℕ)
    (src : readings m (readings s 14) = a) (c : Constants (readings s))
    (fit : readings s 14 + 1 < 2^w) :
    BoundedRun pub macros (.block [.load 16 14, .binary .add 14 14 1]) s m 2
      (fun z => Effect (.ofWords s m) 1 [] z ∧ z.reg 16 = a) := by
  let block := Code.block [.load 16 14, .binary .add 14 14 1]
  have safe : block.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [block, Code.block, Code.fixedSafe, Code.safeReadOnly,
      Code.fixedEval, Code.evalNat, addressOpFits, NatState.ofWords, c.2.1, fit]
  apply (block.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  constructor
  · constructor
    · intro j a' b' _ _
      simp [block, Code.block, Code.fixedEval, Code.evalNat, a',b']
    all_goals simp (config := {decide := true}) [block, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, NatState.ofWords, putDigits,c.2.1]
  · simp (config := {decide := true}) [block, Code.block, Code.fixedEval, Code.evalNat, NatState.ofWords, src]

/-- Exact output of a single record, including its iteration marker and scalar terminator. -/
def recordBits (e : Bool) (a : ℕ) := tags e [true] ++ tags e (pairWord a.bits) ++ tags e [true]

/-- The list scanner concatenates precisely the chunks emitted by this loop. -/
theorem packet_chunk (e : Bool) (a : ℕ) (xs : List ℕ) :
    tags e (packet (a::xs)) = recordBits e a ++ tags e (packet xs) := by
  simp only [packet_cons, tags_append, recordBits]

/-- The complete word body, including its shared-memory source load, fits the linear bit budget. -/
theorem record_run (e : Bool) (s : Bank w) (m : Memory w) (a : ℕ)
    (src : readings m (readings s 14) = a) (c : Constants (readings s))
    (srcFit : readings s 14 + 1 < 2^w)
    (dstFit : readings s 20 + (recordBits e a).length < 2^w) :
    BoundedRun pub macros (record e) s m (11*a.bits.length+11)
      (Effect (.ofWords s m) 1 (recordBits e a)) := by
  let marker := tags e [true]
  let body := tags e (pairWord a.bits)
  let count := 11*a.bits.length+1
  change readings s 20 + ((marker ++ body) ++ marker).length < 2^w at dstFit
  simp only [List.length_append] at dstFit
  have load := load_run (pub := pub) (macros := macros) s m a src c srcFit
  have run := load.seq (b := .seq (emit e 1) (.seq (.whileLt 0 16 (digit e)) (emit e 1)))
    (t := 4+(count+4)) (Q := Effect (.ofWords s m) 1 (recordBits e a)) (by
      rintro t mt ⟨f,hv⟩
      have ct := f.fixed.constants c
      have cur : readings t 20 = readings s 20 := by simpa [NatState.ofWords] using f.destination
      apply (emit_run (pub := pub) (macros := macros) e t mt 1 (by decide) true ct.2.1 ct
        (by change readings t 20 + marker.length < 2^w; omega)).seq
        (b := .seq (.whileLt 0 16 (digit e)) (emit e 1)) (t := count+4)
      intro u mu head
      have cu := head.effect.fixed.constants ct
      have cur' : readings u 20 = readings t 20+marker.length := head.cursor
      apply (inner_run (pub := pub) (macros := macros) e a u mu cu ((head.regs 16 (by decide)).trans hv)
        (by change readings u 20+body.length < 2^w; omega)).seq (b := emit e 1) (t := 4)
      rintro v mv ⟨regs,cv,memory⟩
      have inner : Effect (.ofWords u mu) 0 body (.ofWords v mv) :=
        ⟨fun j _ => regs j, (regs 14 (by decide) (by decide) (by decide)).trans (Nat.add_zero _).symm,cv,memory⟩
      have c' := inner.fixed.constants cu
      change readings v 20 = readings u 20 + body.length at cv
      apply (emit_run (pub := pub) (macros := macros) e v mv 1 (by decide) true c'.2.1 c'
        (by change readings v 20 + marker.length < 2^w; omega)).mono le_rfl
      intro z final
      simpa only [List.nil_append, Nat.add_zero, recordBits] using
        (((f.append head.effect).append inner).append final.effect))
  exact run.mono (by dsimp [count]; omega) (fun _ h => h)

end RoutingISA.CellPacketEncode

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketCopyHeaderLoop

/-! # Reading a little-endian length field on the physical team machine

The descending source cursor addresses the most significant unread digit. The
accumulator at that cursor is the length divided by the corresponding power of two.
Thus every intermediate integer is at most the final payload length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketCopy

open VPVNP.BurstRAM CellPacketEncode

/-- One backwards step reads the next bit and appends it to the accumulator. -/
def headerStep : Code := .block [.binary .sub 21 21 1, .load 16 21,
  .binary .add 22 22 22, .binary .add 22 22 16]

/-- A length scan writes only the data temporary, backwards cursor and accumulator. -/
def HeaderFixed (s t : Reg → ℕ) : Prop := ∀ j, j ≠ 16 → j ≠ 21 → j ≠ 22 → t j = s j

private theorem next_digit (n k : ℕ) :
    n / 2^(k+1) + n / 2^(k+1) + (n.testBit k).toNat = n / 2^k := by
  have bit : (n.testBit k).toNat = n / 2^k % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : n / 2^k % 2 = 1 <;> simp [h]
    omega
  rw [bit, pow_succ, ← Nat.div_div_eq_div_mul]
  omega

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem headerStep_run (s : Bank w) (m : Memory w) (n k : ℕ)
    (c : readings s 1 = 1) (cursor : readings s 21 = readings s 14 + (k+1))
    (acc : readings s 22 = n / 2^(k+1))
    (source : readings m (readings s 14 + k) = (n.testBit k).toNat) (fit : n < 2^w) :
    BoundedRun pub macros headerStep s m 4 (fun z => HeaderFixed (readings s) z.reg ∧
      z.reg 21 = readings s 14 + k ∧ z.reg 22 = n / 2^k ∧ z.mem = readings m) := by
  have cur : readings s 21 - readings s 1 = readings s 14 + k := by omega
  have subfit : readings s 1 ≤ readings s 21 := by omega
  have add := next_digit n k
  have small := (Nat.div_le_self n (2^k)).trans_lt fit
  have safe : headerStep.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [headerStep, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, NatState.ofWords,
      cur, subfit, acc, source, add, small]
    omega
  apply (headerStep.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨fun j h16 h21 h22 => ?_, ?_, ?_, rfl⟩ <;>
    simp (config := {decide := true}) [headerStep, Code.block, Code.fixedEval, Code.evalNat,
      NatState.ofWords, addressOp, *]

/-- Starting at offset `k` with the upper digits already read, the loop loads precisely
those `k` remaining digits and returns the full length without modifying memory. -/
theorem headerLoop_run (s : Bank w) (m : Memory w) (n k : ℕ)
    (one : readings s 1 = 1) (cursor : readings s 21 = readings s 14 + k)
    (acc : readings s 22 = n / 2^k) (fit : n < 2^w)
    (source : ∀ i : Fin k, readings m (readings s 14 + i.val) = (n.testBit i.val).toNat) :
    BoundedRun pub macros (.whileLt 14 21 headerStep) s m (5*k+1) (fun z =>
      HeaderFixed (readings s) z.reg ∧ z.reg 22 = n ∧ z.mem = readings m) := by
  induction k generalizing s m with
  | zero =>
    have same : readings s 21 = readings s 14 := by simpa using cursor
    apply loop_done (show ¬ s 14 < s 21 from not_lt_of_ge same.le)
    exact ⟨fun _ _ _ _ => rfl, by simpa [NatState.ofWords] using acc, rfl⟩
  | succ k ih =>
    obtain ⟨es,t,mt,body,cost,regs,cur,acc',hm⟩ := headerStep_run (pub := pub) (macros := macros)
      s m n k one cursor acc (source ⟨k, by omega⟩) fit
    have hs : readings t 14 = readings s 14 := regs 14 (by decide) (by decide) (by decide)
    change readings t 21 = readings s 14 + k at cur
    change readings mt = readings m at hm
    obtain ⟨fs,z,mz,loop,cost',regs',total,mem⟩ := ih t mt
      ((regs 1 (by decide) (by decide) (by decide)).trans one) (by rw [hs,cur]) acc'
      (fun i => by rw [hm,hs]; exact source i.castSucc)
    refine ⟨_,z,mz,.whileStep (show readings s 14 < readings s 21 by omega) body loop, ?_,
      fun j a b c => (regs' j a b c).trans (regs j a b c), total, mem.trans hm⟩
    change 1 + traceCost (es ++ fs) ≤ _
    rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    omega

end RoutingISA.CellPacketCopy

end BorderVNP
end Computability
end OAI

end
