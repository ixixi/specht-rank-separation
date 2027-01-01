module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0250
public import OAI.Computability.BorderVNP.PlaneProof.S0249
public import OAI.Computability.BorderVNP.PlaneProof.S0242
public import OAI.Computability.BorderVNP.PlaneProof.S0218
public import OAI.Computability.BorderVNP.PlaneProof.S0212
public import OAI.Computability.BorderVNP.PlaneProof.S0189
public import OAI.Computability.BorderVNP.PlaneProof.S0227
public import OAI.Computability.BorderVNP.PlaneProof.S0219
public import OAI.Computability.BorderVNP.PlaneProof.S0247
public import OAI.Computability.BorderVNP.PlaneProof.S0089
public import OAI.Computability.BorderVNP.PlaneProof.S0248

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicSegmentRoundWork

/-!
# Work of the finite sequence of public shortening rounds

The joint congruence threshold and gate polynomial are taken before the
level, the number of copies, and the profile-dependent public arrays. The
number of sites, cables, and tiles is the only linear factor. This includes
both the allocator's actual integer histogram and every moved cable address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.Frame Cover.AddressCircuit Epoch Catalog Hecke TeamScales Filter

variable {J : Type*} [Fintype J] {D q : ℕ} {h η : ℝ} (enum : Fin q ≃ Cube D)
variable (S : J → Finset (HyperbolicHost (Cube D))) (B : ∀ j, PreparedBins D (S j) h η)
variable {M : J → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
variable (nWord : J → ℕ) (perm : ∀ j, M j → Equiv.Perm (Cube D))
variable (word : ∀ j, M j → ProductSample (lattice 1) elliptic (Cube D) (nWord j))

/-- Joint polynomial gate bound for any finite sequence of prepared catalogs. -/
theorem finite_histogram_frames :
    ∃ cut F p : ℕ, ∀ j (d : ℕ) (hd : 1 ≤ d), let l := d+2*nWord j
      let deep := l+2*nWord j
      let tiles := Fintype.card (Cube D → Deck l)
      let bins := Fintype.card (B j).Bin
      cut ≤ deep → ∀ (Data : Type*) [Fintype Data] (V E k w copies L : ℕ), V ≤ 2^k →
        1 ≤ L → deep+1 ≤ L → Nat.clog 2 (V+2*E)+k+Fintype.card Data+1 ≤ L →
        Nat.clog 2 (E+tiles*bins)+(Nat.clog 2 bins+keyWidth q l)+w+1 ≤ L →
        ∀ (field : FieldBit (↥(S j)) (Cube D) deep → Data) (home : Fin E → Fin copies),
        ∃ f, f.size ≤ (V+E+tiles+1)*F*L^p ∧
          HistogramRows (B j) enum (perm j) (word j) hd field home (V := V) (k := k) (w := w) f := by
  classical
  choose cut A a C c H b run using fun j => rawHistogram_frames (B j) enum (perm j) (word j)
  choose F p cost using fun j => histogramCost_polylog (A j) (a j) (C j) (c j) (H j) (b j)
    (Fintype.card (B j).types) (Fintype.card (B j).Bin)
  refine ⟨Finset.univ.sup cut,Finset.univ.sup F,Finset.univ.sup p,?_⟩
  intro j d hd l deep tiles bins hcut Data inst V E k w copies L fit hL hdeep hr hw field home
  obtain ⟨f,hf,sem⟩ := run j d hd ((Finset.le_sup (Finset.mem_univ j)).trans hcut)
    Data V E k w copies fit field home
  have hdl : d+1 ≤ L := (show d+1 ≤ deep+1 by dsimp [deep,l]; omega).trans hdeep
  have hs := cost j V E k d deep (Fintype.card Data) tiles (keyWidth q l) w L hL hdeep hdl hr hw
  refine ⟨f,hf.trans (hs.trans ?_),sem⟩
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Finset.le_sup (Finset.mem_univ j)))
    (Nat.pow_le_pow_right hL (Finset.le_sup (Finset.mem_univ j)))

/-- The public gate count, including epochs and teams, fits the exponent
of Proposition 7.2 under the physical descriptor, tile and word caps. -/
theorem eventually_histogram_work {α τ growth : ℝ} {fan : ℕ} (hα : α < 1/1000)
    (hτ : 0 < τ) (hτ' : τ < α/100) (hfan : 1 ≤ fan) (hteams : τ*Real.logb 2 fan ≤ α)
    (hg : 1 ≤ growth) (hsmall : τ*Real.logb 2 growth ≤ α/10) (u : ℕ) :
    ∃ cut : ℕ, ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ Z : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      ∀ j (d : ℕ) (hd : 1 ≤ d), let l := d+2*nWord j
        let deep := l+2*nWord j
        let tiles := Fintype.card (Cube D → Deck l)
        let bins := Fintype.card (B j).Bin
        let L := Z*logWidth r n^u
        cut ≤ deep → ∀ (Data : Type*) [Fintype Data] (V E k w copies : ℕ), V ≤ 2^k →
          (V+E+tiles+1 : ℝ) ≤ A*(r*(n : ℝ)^(9/10 : ℝ))*(growth^epochs τ n * TeamScales.width n α) →
          deep+1 ≤ L → Nat.clog 2 (V+2*E)+k+Fintype.card Data+1 ≤ L →
          Nat.clog 2 (E+tiles*bins)+(Nat.clog 2 bins+keyWidth q l)+w+1 ≤ L →
          ∀ (field : FieldBit (↥(S j)) (Cube D) deep → Data) (home : Fin E → Fin copies),
            ∃ f, HistogramRows (B j) enum (perm j) (word j) hd field home (V := V) (k := k) (w := w) f ∧
              (epochs τ n : ℝ)*teams α τ fan n*f.size < r*(n : ℝ)^(93/100 : ℝ) := by
  obtain ⟨cut,F,p,rows⟩ := finite_histogram_frames enum S B nWord perm word
  obtain ⟨ω,hω,resources⟩ := Packing.eventually_sparse_resources hα hτ hτ' hfan hteams hg hsmall (u*p)
  refine ⟨cut,ω,hω,?_⟩
  intro A hA Z
  filter_upwards [resources 1 (by norm_num), resources (A*F*(Z:ℝ)^p) (by positivity)] with n localCap budget
  intro r hr hmax j d hd l deep tiles bins L hcut Data inst V E k w copies fit hcap hdeep hrw hsw field home
  obtain ⟨f,hs,sem⟩ := rows j d hd hcut Data V E k w copies L fit (by omega) hdeep hrw hsw field home
  refine ⟨f,sem,?_⟩
  have hc := (localCap r hr hmax).2.1
  simp only [one_mul] at hc
  have vol : growth^epochs τ n*(TeamScales.width n α : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) :=
    hc.trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have size : (f.size : ℝ) ≤ (V+E+tiles+1 : ℝ)*F*((Z : ℝ)*(logWidth r n : ℝ)^u)^p := by
    exact_mod_cast hs
  calc
    _ ≤ (epochs τ n : ℝ)*teams α τ fan n*((A*(r*(n : ℝ)^(9/10 : ℝ))*(n : ℝ)^(1/100 : ℝ))*F*
        ((Z : ℝ)*(logWidth r n : ℝ)^u)^p) := by
      have cap := hcap.trans (mul_le_mul_of_nonneg_left vol (by positivity))
      gcongr
      exact size.trans (by gcongr)
    _ = (A*F*(Z : ℝ)^p)*(epochs τ n : ℝ)*teams α τ fan n*(r*(n : ℝ)^(9/10 : ℝ))*
        (n : ℝ)^(1/100 : ℝ)*(logWidth r n : ℝ)^(u*p) := by rw [mul_pow,←pow_mul]; ring
    _ < _ := (budget r hr hmax).2.2

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicDirectoryColumns

/-! # All fields required by the checked old-cable directory

The width and endpoints of an occupied edge are read from the original raw
array, even for inactive or width-zero cables. Occupancy is its independent
saved flag. Every successor padding pointer reads an existing old source
pointer. The single orientation literal is shared by all rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDirectory

open Crossing SeedIntervals StaticRows PublicEndpoints PublicPopulation Packing DirectoryCircuit
open ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {σ Data : Type*} {E V k w D : ℕ}

/-- Saved wires, numeric bin bits and the shared positive-orientation literal. -/
abbrev Table (σ : Type*) (E k : ℕ) := (σ ⊕ Fin E × Fin k) ⊕ Unit

/-- Attach the true orientation bit after the stable key table. -/
noncomputable def withOrientation [Fintype σ] (keys : Frame σ (σ ⊕ Fin E × Fin k)) : Frame σ (Table σ E k) :=
  (((Frame.initial (id : σ ⊕ Fin E × Fin k → σ ⊕ Fin E × Fin k)).step fun _ : Unit => .const true).withInput).subst keys

/-- All old operands and keys are forwarded and the orientation is a single additional gate. -/
theorem withOrientation_size [Fintype σ] (keys : Frame σ (σ ⊕ Fin E × Fin k)) :
    (withOrientation keys).size ≤ keys.size+1 := by
  have h := Frame.step_size_le (Frame.initial (id : σ ⊕ Fin E × Fin k → σ ⊕ Fin E × Fin k))
    (fun _ : Unit => .const true) 1 (fun _ => le_rfl)
  simpa [withOrientation] using Nat.add_le_add_left h keys.size

/-- Operand wires of the public population contract, using the old raw width column. -/
def populationPins (live : Fin E → σ) (raw : PublicEndpoints.Inputs Data V E w w → σ) :
    Pins (Fin E) (Table σ E k) k w where
  active u := .inl (.inl (live u))
  key u j := .inl (.inr (u,j))
  width u j := .inl (.inl (raw (.inr (u,.inl j))))

/-- Occupancy, signed orientation, source, destination, and padding operands
for the exact old interval directory. -/
def columns (occ : Fin E → σ) (raw : PublicEndpoints.Inputs Data V E w w → σ) : Columns (Table σ E k) E D w where
  occupied u := .inl (.inl (occ u))
  positive _ := .inr ()
  endpoint u s j := .inl (.inl (raw (.inr (u,.inr (s,j)))))
  padding r j := .inl (.inl (raw (.inr (r.1,.inr (true,j)))))

variable {m nSeeds : ℕ} {K : Type*} [Field K] [NeZero D] (e : PaidIdentity K D m)
    {P : Type*} {bits : P → ℕ} (pack : Pack D P bits K) (oldSite : pack.layout.Site ↪ Fin V)
    (rows : pack.layout.Edge ↪ Fin E) (oldDummy : Fin E → pack.layout.Site)
    {A : Type} [Fintype A] (bin : pack.layout.Edge → Option A)
    (seed : A ≃ Fin nSeeds) (code : A ↪ Fin (2^k))

omit [NeZero D] [Fintype A] in
/-- A real raw pointer table and the true numeric-key stage satisfy every
field of the serializer's `Ready` contract. No valid-row assumption is
required on the raw inputs outside their sparse, padded representation. -/
theorem ready_of_keys [Fintype σ] (keys : Frame σ (σ ⊕ Fin E × Fin k)) (live : Fin E → σ)
    (oldWidth : Fin E → Fin w → σ) (occ : Fin E → σ) (raw : PublicEndpoints.Inputs Data V E w w → σ)
    (x : σ → Bool) (saved : ∀ s, keys.eval x (.inl s) = x s)
    (present : ∀ u, x (occ u) = true ↔ u ∈ Set.range rows)
    (pointers : PublicEndpoints.Represents pack.layout oldSite rows oldDummy (x ∘ raw))
    (hist : PublicPopulation.Represents (addressedPins live oldWidth) pack.layout bin rows code (keys.eval x))
    {S : ℕ} (total : (∑ c, pack.layout.width c) ≤ S) (word : Nat.clog 2 (widthMultiplier e*S+1) ≤ w) :
    Ready e (populationPins live raw) (columns occ raw) code seed pack bin (fun _ => true)
      oldSite rows (nextDummy e pack rows oldDummy seed) ((withOrientation keys).eval x) := by
  have left (j : σ ⊕ Fin E × Fin k) : (withOrientation keys).eval x (.inl j) = keys.eval x j := by simp [withOrientation]
  have pass (i : σ) : (withOrientation keys).eval x (.inl (.inl i)) = x i := (left (.inl i)).trans (saved i)
  have hw (c : pack.layout.Edge) : value (fun j => x (raw (.inr (rows c,.inl j)))) = pack.layout.width c :=
    (pointers.widths (rows c)).trans (Names.width_slot pack.layout rows oldDummy c)
  have haddr (u : Fin E) (s : Bool) : value (fun j => x (raw (.inr (u,.inr (s,j))))) =
      (storedSite pack.layout oldSite rows oldDummy u s).val := pointers.addresses u s
  refine ⟨⟨?_,?_,?_,?_⟩,bin_room e pack bin total word,?_,?_,?_,?_,?_⟩
  · intro c
    exact (left _).trans (hist.active c)
  · intro u hu
    exact (left _).trans (hist.absent u hu)
  · intro c a ha
    simpa only [populationPins,addressedPins,Function.comp_def,left] using hist.address c a ha
  · intro c _ _
    simpa only [populationPins,Function.comp_def,pass] using hw c
  · intro c
    simpa only [populationPins,Function.comp_def,pass] using hw c
  · intro u
    simpa only [columns,pass] using present u
  · intro c
    simp [columns,withOrientation,BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]
  · intro c
    have hs := (haddr (rows c) true).trans
      (congrArg (fun v => (oldSite v).val) (Names.src_slot pack.layout rows oldDummy c))
    have hd := (haddr (rows c) false).trans
      (congrArg (fun v => (oldSite v).val) (Names.dst_slot pack.layout rows oldDummy c))
    simpa only [columns,Function.comp_def,pass] using And.intro hs hd
  · intro r
    simpa only [columns,Function.comp_def,pass,nextDummy_band] using haddr r.1 true

end Shortening.PublicDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicPreBatchSample

/-!
# Site reconstruction for the same selected geometric sample as the histogram

Use the actual permutation and Hecke words to index the finite pattern. The
forward deck translation multiplies all sites in that copy, and the seed
array enumerates the genuine product tile and relative chart bin. The site
table only reads occupied old slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Cover Cover.Frame Cover.AddressCircuit Hecke Epoch Catalog Framed Crossing CombiningStep Packing PackMotions
open PreparedBins PublicSegments
open scoped Classical

variable {D n m q copies d lev : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
variable {M : Type} [DecidableEq M] (index : M ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)

/-- Relative site pattern used by this prepared segment catalog. -/
noncomputable abbrev sitePattern := publicPattern (fun t : B.types => t.val.radius) B.chart n

/-- The finite selector's candidate index in the site's canonical motion ordering. -/
noncomputable def candidateIndex : M ≃ Fin (sitePattern (n := n) B).moves :=
  index.trans (publicMoveCode (fun t : B.types => t.val.radius) B.chart n)

/-- Reading the selected candidate from the whole-pack sample uses the selector's own ordering. -/
noncomputable def sampledChoice {l : ℕ} (s : PackSample (lattice 1) elliptic (Cube D) l n) : M :=
  index.symm (s.1,s.2.1)

/-- Reindexing a quotient name changes only the expression for its integer depth. -/
def deckCast {a b : ℕ} (h : a=b) (x : Deck a) : Deck b := h ▸ x

private theorem deckCast_out {a b : ℕ} (h : a=b) (x : Deck a) :
    deckCast h x = (x.out : Deck b) := by
  cases h
  exact (QuotientGroup.out_eq' x).symm

private theorem projection_cast {I : Type} {a b : ℕ} (h : a=b) (x : HyperbolicHost I) :
    productProjection b x = levelCast h (productProjection a x) := by cases h; rfl

variable [NeZero D] {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K)
variable (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (lev+1+2*n))
variable (active : ∀ i, (input i).layout.Edge → Bool) (L : Labels B input active sites)
variable (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) n)

set_option maxHeartbeats 1200000 in
/-- Site rows and histogram rows use the same labels and the same whole-pack
sample. Starting with only the actual raw site fields and selected motions,
the compiled preparation satisfies every occupied site and seed read of the
physical combining step. -/
theorem sampled_preFields_reads {V E k w seeds : ℕ} {Data : Type*} (hd : 1 ≤ d)
    (level : lev+1=d+2*n) (home : Fin V → Fin copies) (old : (parallelPacks input).layout.Site ↪ Fin V)
    (owner : ∀ v, home (old v) = v.1)
    (seed : ((Cube D → Deck (lev+1)) × B.Bin) ≃ Fin seeds)
    (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data) (raw : Raw Data V E k w → Bool)
    (lifts : ∀ i, (input i).layout.Site → HyperbolicHost (Cube D))
    (hlifts : ∀ i v, productProjection (lev+1+2*n) (lifts i v) = sites i v)
    (hmem : ∀ i v, normalize (lifts i v) ∈ S)
    (valid : ∀ (v : (parallelPacks input).layout.Site), relativeAt (d+2*n+2*n) (by omega)
      (levelCast (congrArg (·+2*n) level) (sites v.1 v.2)) ∈ S)
    (payload : ∀ (v : (parallelPacks input).layout.Site) j, raw (.inr (.inl (old v,field j))) =
      siteAtBits (by omega) (levelCast (congrArg (·+2*n) level) (sites v.1 v.2)) (valid v) j)
    (g : Placement (m := m) (parallelPacks input) (jointBin input (B.tag input active L.kind L.lift) ω)
      (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart) (Cube D) (SurfaceHost (Cube D) (lev+1)))
    (hold : g.old = movedOld input ω sites)
    (hchart : g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart)
    (hproject : g.project = fun a => tileProject a.1) :
    let radius := fun t : B.types => t.val.radius
    let bin := jointBin input (B.tag input active L.kind L.lift) ω
    let perm := CanonicalPlacement.perm radius B.chart
    let pub := publicPlacementForBin radius B.chart input sites ω bin S lifts hlifts hmem g hold hchart hproject
    let choices := fun i => sampledChoice index (ω i)
    let shifts := fun i j => deckCast level ((ω i).2.2 j)
    let x := Sum.elim (motionWires enum choices shifts) raw
    PlacementReads (parallelPacks input) bin perm enum (sitePattern B) S home g pub old seed.toEmbedding
      (preFields enum (sitePattern B) (candidateIndex B index) field seed (seedCode radius B.chart n)
        (fun a i => deckCast level (a.1 i)) x) := by
  intro radius bin perm pub choices shifts x
  have lift (v : (parallelPacks input).layout.Site) : productProjection (d+2*n+2*n) (lifts v.1 v.2) =
      levelCast (congrArg (·+2*n) level) (sites v.1 v.2) := by
    rw [← hlifts v.1 v.2]
    exact projection_cast _ _
  apply preFields_reads enum (sitePattern B) (parallelPacks input) bin perm home g pub old seed
    (candidateIndex B index) field choices shifts _ _ raw (by change 0 < d+2*n+2*n; omega)
    (fun v => levelCast (congrArg (·+2*n) level) (sites v.1 v.2)) valid lift payload
  · intro v
    rw [owner]
    exact congrArg (publicMoveCode radius B.chart n) (index.apply_symm_apply ((ω v.1).1,(ω v.1).2.1))
  · intro v i
    rw [owner]
    exact deckCast_out level ((ω v.1).2.2 i)
  · intro s; rfl
  · intro s i
    exact deckCast_out level (s.1 i)

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRoundCost

/-! # Uniform sparse cost of the complete checked successor

The population, exclusive offsets and all inverse-seed reads run sorting networks on
rectangles of real rows and bins. Their gate bounds and the fixed paid template costs
are linear in the site, cable and seed counts together, up to a polynomial in the
address and count widths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.PublicEndpoints.Successor
open Crossing BankCircuit

private theorem power_le {x l p j : ℕ} (hx : x ≤ l) (hl : 1 ≤ l) (hj : j ≤ p) :
    x^j ≤ l^p := (Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right hl hj)

private theorem offset_lanes (b k w : ℕ) :
    (k+w)*3 + ((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + w*(60*k+40*w+63) +
      b^2*(24*(w+b)+1) ≤ 200*(b+k+w+1)^3 := by ring_nf; omega

private theorem padding (m : ℕ) : 2^(Nat.clog 2 m) ≤ 2*(m+1) := by
  by_cases hm : m = 0
  · simp [hm]
  · exact (TeamSorting.padding_lt_twice (Nat.pos_of_ne_zero hm)).le.trans (by omega)

private theorem counts_costs {σ : Type*} {A : Type} [Fintype σ] [Fintype A] {M k w l s : ℕ}
    (p : PublicPopulation.Pins (Fin M) σ k w) (code : A ↪ Fin (2^k))
    (hl : 1 ≤ l) (hs : 3 ≤ s) (words : Nat.clog 2 (Fintype.card A+M)+k+w+1 ≤ l) :
    let Q := Fintype.card A+M+1
    (PublicPopulation.offsets p).size ≤ 1+400*Q*l^s ∧
      (PublicPopulation.frame p code).size ≤ 400*Q*l^s ∧
      2*Q*PublicPopulation.laneCost (Nat.clog 2 (Fintype.card A+M)) k w ≤ 400*Q*l^s := by
  intro Q
  let b := Nat.clog 2 M
  have hb : b ≤ Nat.clog 2 (Fintype.card A+M) := Nat.clog_mono_right _ (Nat.le_add_left _ _)
  have h3 := power_le (show b+k+w+1 ≤ l by omega) hl hs
  have hq : 2^b ≤ 2*Q := (padding M).trans (by dsimp [Q]; omega)
  have h : (PublicPopulation.offsets p).size ≤ 1 + 2*Q*(200*l^s) :=
    (PublicPopulation.offsets_size p).trans (Nat.add_le_add_left
      (Nat.mul_le_mul hq ((offset_lanes _ _ _).trans (Nat.mul_le_mul_left 200 h3))) 1)
  have hc := (PublicPopulation.laneCost_le (Nat.clog 2 (Fintype.card A+M)) k w).trans
    (Nat.mul_le_mul_left 200 (power_le words hl hs))
  have sort : 2*Q*PublicPopulation.laneCost (Nat.clog 2 (Fintype.card A+M)) k w ≤ 400*Q*l^s :=
    (Nat.mul_le_mul_left _ hc).trans_eq (by ring)
  have hp := PublicPopulation.frame_size p code
  simp only [Fintype.card_fin,Nat.add_comm M (Fintype.card A)] at hp
  exact ⟨h.trans_eq (by ring), hp.trans sort, sort⟩

private theorem guard_cost (t w l p : ℕ) (hl : 1 ≤ l) (hw : w+Nat.clog 2 (t+1)+1 ≤ l) (hp : 2 ≤ p) :
    guardBudget t w ≤ ((t+1)+(2*t+1)*100+33)*l^p := by
  let W := w+Nat.clog 2 (t+1)
  have h1 : W ≤ l^p := by simpa only [pow_one] using power_le (j := 1) (show W ≤ l from by omega) hl (show 1 ≤ p from by omega)
  have h2 := power_le (show W+1 ≤ l from hw) hl hp
  have hpos := Nat.one_le_pow p l hl
  change (t+1)*W + (2*t+1)*(100*(W+1)^2) + (30*W+3) ≤ _
  nlinarith only [Nat.mul_le_mul_left (t+1) h1, Nat.mul_le_mul_left ((2*t+1)*100) h2,
    h1,hpos]

/-- Concrete single-round estimate, with constants before the variable level, seed and port
types. The incoming site batch is charged separately and can be shared across all outputs. -/
theorem round_cost_polylog {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    (C E C' E' G H : ℕ) :
    ∃ F s : ℕ, ∀ {A : Type} {σ : Type*} [Fintype A] [Fintype σ] (M V k w d l : ℕ)
      (p : PublicPopulation.Pins (Fin M) σ k w) (code : A ↪ Fin (2^k)), 1 ≤ l → d+1 ≤ l →
      Nat.clog 2 (Fintype.card A+M)+k+w+1 ≤ l → w+Nat.clog 2 (e.count+1)+1 ≤ l →
      let a := Fintype.card A
      roundSourceCost a D M k w C E C' E' e.count (PublicPopulation.offsets p).size (PublicPopulation.frame p code).size +
        ((1+siteCapacity e V a)*G*(d+1)^H + (cost e M a w + 3*edgeCapacity e M a)) ≤ (V+M+a+1)*F*l^s := by
  let s := max (max E E') (max H 3)
  let b := Fintype.card (Band D)
  let f := Fintype.card (Band D × Bool)
  let v := Fintype.card (TemplateSite e)
  let z := Fintype.card (TemplateEdge e)
  let ops := ∑ u : TemplateEdge e, BankCircuit.nodeBudget e u
  let guard := (e.count+1)+(2*e.count+1)*100+33
  let scatter := 400+2+C+1+PoolCircuit.endpointNodes D*100+1+f*400
  let src := 401+scatter+b*48+1+b*3300+(1+D*400)+(400+2+C')+(1+guard)+3
  let geom := (2+v)*G + (3+(2*D+1)*3*(2*StaticTerminalCircuit.nodeBudget e*100+256)+4*ops*100) +
    3*(3*(2*D+1)+z)
  refine ⟨src+geom,s,?_⟩
  intro A σ _ _ M V k w d l pins code hl hd hw hg a
  let N := V+M+a+1
  let L := l^s
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hL : 1 ≤ L := Nat.one_le_pow s l hl
  have ha : a ≤ N := by dsimp [N]; omega
  have hM : M ≤ N := by dsimp [N]; omega
  have hV : V ≤ N := by dsimp [N]; omega
  have hab : a+M+1 ≤ N := by dsimp [N]; omega
  have h3 : 3 ≤ s := by dsimp [s]; omega
  have hw' : w+1 ≤ l := by omega
  have h₁ : w ≤ L := by simpa only [pow_one] using power_le (j := 1) (show w ≤ l from by omega) hl (show 1 ≤ s from by omega)
  have h₂ : (w+1)^2 ≤ L := power_le hw' hl (by omega)
  have hE : (w+1)^E ≤ L := power_le hw' hl (by dsimp [s]; omega)
  have hE' : (w+1)^E' ≤ L := power_le hw' hl (by dsimp [s]; omega)
  have hH : (d+1)^H ≤ L := power_le hd hl (by dsimp [s]; omega)
  obtain ⟨offset,pop,sort⟩ := counts_costs pins code hl h3 hw
  have hq : 400*(a+M+1)*L ≤ 400*N*L := Nat.mul_le_mul_right L (Nat.mul_le_mul_left 400 hab)
  have ho : (PublicPopulation.offsets pins).size ≤ 401*N*L :=
    (offset.trans (Nat.add_le_add_left hq 1)).trans (by nlinarith only [Nat.mul_pos hN hL])
  have hpop := pop.trans hq
  have hsort := sort.trans hq
  have one : 1 ≤ N*L := Nat.mul_pos hN hL
  have Aprod (t : ℕ) {x : ℕ} (hx : x ≤ L) : a*(t*x) ≤ N*(t*L) :=
    Nat.mul_le_mul ha (Nat.mul_le_mul_left t hx)
  have Mprod (t : ℕ) {x : ℕ} (hx : x ≤ L) : M*t*x ≤ N*t*L :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ hM) hx
  have hsc : PoolCircuit.scatterCost a M D C E k w ≤ scatter*N*L := by
    unfold PoolCircuit.scatterCost
    dsimp only [scatter,f]
    nlinarith only [hsort, one, Aprod C hE, Aprod (PoolCircuit.endpointNodes D*100) h₂,
      Nat.mul_le_mul_left (Fintype.card (Band D × Bool)) hsort]
  have hg' := guard_cost e.count w l s hl hg (by omega)
  have hguard : a*guardBudget e.count w ≤ N*(guard*L) := Nat.mul_le_mul ha hg'
  have haL : a ≤ N*L := ha.trans (Nat.le_mul_of_pos_right _ hL)
  have hs : roundSourceCost a D M k w C E C' E' e.count (PublicPopulation.offsets pins).size
      (PublicPopulation.frame pins code).size ≤ src*N*L := by
    unfold roundSourceCost
    dsimp only [src,b]
    nlinarith only [ho,hsc,Mprod (Fintype.card (Band D)*48) h₁,one,
      Mprod (Fintype.card (Band D)*3300) h₂,Nat.mul_le_mul_left D hsort,hpop,Aprod C' hE',hguard,haL]
  have hsite : 1+siteCapacity e V a ≤ (2+v)*N := by
    change 1+(V+a*v) ≤ _
    nlinarith only [hN,hV,Nat.mul_le_mul_right v ha]
  have hgeo := Nat.mul_le_mul (Nat.mul_le_mul_right G hsite) hH
  have hterm : 1+3*w ≤ 4*L := by omega
  have hnodes : 2*StaticTerminalCircuit.nodeBudget e*(100*(w+1)^2)+64*(1+3*w) ≤
      (2*StaticTerminalCircuit.nodeBudget e*100+256)*L := by
    nlinarith only [Nat.mul_le_mul_left (2*StaticTerminalCircuit.nodeBudget e*100) h₂,hterm]
  have htcost := Nat.mul_le_mul (Nat.mul_le_mul_right 3 (Nat.mul_le_mul_right (2*D+1) hM)) hnodes
  have hcost : cost e M a w ≤ (3+(2*D+1)*3*(2*StaticTerminalCircuit.nodeBudget e*100+256)+4*ops*100)*N*L := by
    change 3 + M*(2*D+1)*3*(2*StaticTerminalCircuit.nodeBudget e*(100*(w+1)^2)+64*(1+3*w)) +
      a*(4*ops*(100*(w+1)^2)) ≤ _
    nlinarith only [one,htcost,Aprod (4*ops*100) h₂]
  have hedge : edgeCapacity e M a ≤ (3*(2*D+1)+z)*N := by
    rw [edgeCapacity_eq]
    change 3*(2*D+1)*M+z*a ≤ _
    nlinarith only [Nat.mul_le_mul_left (3*(2*D+1)) hM,Nat.mul_le_mul_left z ha]
  have heL := hedge.trans (Nat.le_mul_of_pos_right _ hL)
  change _ ≤ N*(src+geom)*L
  dsimp only [geom]
  nlinarith only [hs,hgeo,hcost,heL]

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenCompiledPhysicalSource

/-! # Calibrated-width candidate tables from classified physical cable records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PreparedBins PackMotions PublicPopulation Hecke
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

private noncomputable def nativeVolume (D l : ℕ) := Fintype.card (Cube D → Deck l)
private theorem nativeVolume_nat (D l : ℕ) : nativeVolume D l = Nat.card (Cube D → Deck l) :=
  Nat.card_eq_fintype_card.symm

open scoped BorderVNP.Epoch.Cube

private theorem nativeVolume_eq (D l : ℕ) : nativeVolume D l = Fintype.card (Cube D → Deck l) :=
  (nativeVolume_nat D l).trans Nat.card_eq_fintype_card

private theorem count_le_total {D : ℕ} {Port : Type*} {bits : Port → ℕ} (N : Network D Port bits)
    {Bin : Type} (tag : N.Edge → Option Bin) (b : Bin) : SeedIntervals.count N tag b ≤ ∑ e, N.width e := by
  rw [SeedIntervals.count_eq_sum]
  exact Finset.sum_le_sum fun _ _ => by split <;> omega

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)

/-- The same physical candidate table works at every sufficiently wide word size. -/
theorem classifiedTablesAtWidth :
    ∃ A p : ℕ, ∀ (r l : ℕ) (hr : 1 ≤ r) (_ : l = r+2*n) (w copies : ℕ)
      {Data : Type*} [Fintype Data] (sites rows nameWidth : ℕ) (home : Fin rows → Fin copies)
      (field : FieldBit (↥S) (Cube D) (l+2*n) → Data),
      let vol := Fintype.card (Cube D → Deck l)
      ∃ f : Frame (Classified Data (↥B.types) sites rows nameWidth w) (PackTables B.Bin q l m w copies),
        (∀ T, rows ≤ T → w ≤ Nat.clog 2 (T+1) →
          f.size ≤ 1+(rows+copies*(vol+1))*A*(Nat.clog 2 (T+vol+2)+1)^p) ∧
        ∀ {Port : Type} {bits : Port → ℕ} {K : Type*} (input : Fin copies → Pack D Port bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (points : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (l+2*n))
          (L : Labels B input active points) (slot : (parallelPacks input).layout.Edge ↪ Fin rows)
          (_ : ∀ a, home (slot a) = a.1) (x : Classified Data (↥B.types) sites rows nameWidth w → Bool),
          PhysicalReads B enum (by omega) field input active points L slot x →
          ∀ H : ℕ, H < 2^w → (∀ i, (∑ a, (input i).layout.width a) ≤ H) →
          tableCount (f.eval x) = B.deckCounts input active L.kind L.lift enum index ∧
            ∀ i j b g, B.deckCounts (d := l) input active L.kind L.lift enum index i j b g ≤ H := by
  obtain ⟨A,p,tables⟩ := physicalPackTables_frames B enum (fun i => (index i).1) (fun i => (index i).2)
  refine ⟨A,p,?_⟩
  intro r l hr hl w copies Data instData sites rows nameWidth home field
  subst l
  intro vol
  obtain ⟨table,hs,he⟩ := tables r hr sites rows nameWidth w copies home field
  refine ⟨table,?_,?_⟩
  · intro T hrows hbits
    have h₁ : table.size ≤ 1+(rows+copies*(nativeVolume D (r+2*n)+1))*A*
        (Nat.clog 2 (T+nativeVolume D (r+2*n)+2)+1)^p := hs T hrows hbits
    rwa [nativeVolume_eq] at h₁
  · intro Port bits K input active points L slot own x reads H hH htotal
    have cap i j b : SeedIntervals.count (input i).layout
        (candidateTag B input active points L i (index j).1 (index j).2) b ≤ H :=
      (count_le_total (input i).layout _ _).trans (htotal i)
    constructor
    · funext i j b g
      exact he input active points L slot own x reads (fun i j b => (cap i j b).trans_lt hH) i j b g
    · intro i j b g
      exact cap i j (g ∘ enum.symm,b)

/-- Compute all candidate populations at the public score width. The physical
level is named separately from the depth used by the cleared motion program,
so the result also splices into a selector calibrated at a fixed depth offset. -/
theorem classifiedTablesAt :
    ∃ A p : ℕ, ∀ (r l : ℕ) (hr : 1 ≤ r) (_ : l = r+2*n) (P H copies : ℕ)
      {Data : Type*} [Fintype Data] (sites rows nameWidth : ℕ) (home : Fin rows → Fin copies)
      (field : FieldBit (↥S) (Cube D) (l+2*n) → Data),
      let vol := Fintype.card (Cube D → Deck l)
      let w := AddressCircuit.packWidth vol P copies H
      ∃ f : Frame (Classified Data (↥B.types) sites rows nameWidth w) (PackTables B.Bin q l m w copies),
        f.size ≤ 1+(rows+copies*(vol+1))*A*(Nat.clog 2 (packPadding rows vol P copies H+vol+2)+1)^p ∧
        ∀ {Port : Type} {bits : Port → ℕ} {K : Type*} (input : Fin copies → Pack D Port bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (points : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (l+2*n))
          (L : Labels B input active points) (slot : (parallelPacks input).layout.Edge ↪ Fin rows)
          (_ : ∀ a, home (slot a) = a.1) (x : Classified Data (↥B.types) sites rows nameWidth w → Bool),
          PhysicalReads B enum (by omega) field input active points L slot x →
          (∀ i, (∑ a, (input i).layout.width a) ≤ H) →
          tableCount (f.eval x) = B.deckCounts input active L.kind L.lift enum index ∧
            ∀ i j b g, B.deckCounts (d := l) input active L.kind L.lift enum index i j b g ≤ H := by
  obtain ⟨A,p,tables⟩ := classifiedTablesAtWidth B enum index
  refine ⟨A,p,?_⟩
  intro r l hr hl P H copies Data instData sites rows nameWidth home field vol w
  obtain ⟨table,hs,he⟩ := tables r l hr hl w copies sites rows nameWidth home field
  obtain ⟨hrows,hbits⟩ := packPadding_fits rows vol P copies H
  exact ⟨table,hs _ hrows hbits,fun input active points L slot own x reads htotal =>
    he input active points L slot own x reads H (packWidth_fits vol P copies H).2.1 htotal⟩

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridBoxBudget

/-! # Stored metadata and expanded visits of an initial private cell

The Boolean table at a trivalent site has at most eight rows and three arguments.
A unary source uses one wire address and one external report port. The actual sparse
packet stores the one-copy factors once and the repeated physical box as one record.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Finset
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C) {m n s : ℕ}
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (rules : ∀ v : {v : N.Site // cell v = c}, Rule N v.val)

/-- Bounding the three actual fields of a reported-use port is sufficient for a unary
descriptor. Boolean truth tables have no named report fields. -/
def Rule.reportBound {N : Network D P bits} {v : N.Site} (U : ℕ) : Rule N v → Prop
  | .truth _ => True
  | .unary _ p => p.base ≤ U ∧ p.copyStride ≤ U ∧ p.laneStride ≤ U

/-- At degree three the one-copy comparison matrix has at most `(3+1)*(8+1)` entries. -/
theorem rule_staticMass_le (v : {v : N.Site // cell v = c})
    (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val)))
    (degree : Fintype.card (CellBox.Lane N v.val) ≤ 3) (a : Rule N v.val) :
    (ruleFactor N cell c edgeID portID v order a).staticMass ≤ 36 := by
  cases a with
  | unary => change 1 ≤ 36; decide
  | truth =>
    simp only [ruleFactor,Factor.staticMass,boolRows,List.length_ofFn]
    exact Nat.mul_le_mul (Nat.succ_le_succ degree)
      (Nat.succ_le_succ (Nat.pow_le_pow_right (by decide : 0 < 2) degree))

/-- Every transported field of one stored factor is bounded by the actual cell stride,
the bounds on its report port and the constant eight for table row counts. -/
theorem rule_factorFields (v : {v : N.Site // cell v = c})
    (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val)))
    (degree : Fintype.card (CellBox.Lane N v.val) ≤ 3) {U : ℕ}
    (h8 : 8 ≤ U) (hs : stride N cell c ≤ U) (a : Rule N v.val) (hp : a.reportBound U) :
    Packet.FactorFields (ruleFactor N cell c edgeID portID v order a) U := by
  cases a with
  | unary l p =>
    exact ⟨⟨trivial,(lane N cell c edgeID portID v l).isLt.le.trans hs,hp⟩,trivial⟩
  | truth f =>
    have hr := Nat.pow_le_pow_right (by decide : 0 < 2) degree
    refine ⟨⟨⟨?_,?_⟩,?_⟩,trivial⟩
    · simpa only [List.length_ofFn] using degree.trans (by omega : 3 ≤ U)
    · simpa only [boolRows,List.length_ofFn] using hr.trans h8
    · intro i hi
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
      exact (lane N cell c edgeID portID v (order.symm j)).isLt.le.trans hs

/-- The sole box block has its original base, copy count, full cell stride and stored
factor list. Its expanded visit count is copies times the number of fine sites. -/
theorem directory_blocks (b : ℕ) :
    (directory N cell c siteID edgeID portID rules b).blocks =
      [⟨0,b,stride N cell c,factors N cell c siteID edgeID portID rules⟩] := rfl

/-- Number of expanded visits is exact for every copy count, including zero. -/
theorem directory_visitCount (b : ℕ) :
    (directory N cell c siteID edgeID portID rules b).visitCount =
      b*Fintype.card {v : N.Site // cell v = c} := by
  simp only [Directory.visitCount,directory_blocks,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero,factors,List.length_map,siteList_length]

set_option maxRecDepth 8000 in
/-- Static sweep size charges the one-copy factors only; copy repetition remains a
single public record. -/
theorem directory_boxMass (b : ℕ)
    (deg : ∀ v : {v : N.Site // cell v = c}, Fintype.card (CellBox.Lane N v.val) ≤ 3) :
    (directory N cell c siteID edgeID portID rules b).boxMass ≤
      5 + 360001*Fintype.card {v : N.Site // cell v = c} := by
  let vs := siteList N cell c siteID
  let fs := factors N cell c siteID edgeID portID rules
  have hh : (fs.map (fun f => 10000*f.staticMass)).sum ≤ 360000 * vs.length := by
    unfold fs factors
    rw [List.map_map]
    have hi := List.sum_le_sum (l := vs) (g := Function.const _ 360000)
      (fun v _ => Nat.mul_le_mul_left 10000 (rule_staticMass_le N cell c edgeID portID v
        (Fintype.equivFin _) (deg v) (rules v)))
    simp only [List.map_const,List.sum_replicate,nsmul_eq_mul,Nat.cast_id] at hi
    rw [Nat.mul_comm 360000]
    exact hi
  simp only [Directory.boxMass,sweepMass,directory_blocks,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero]
  change 4 + fs.length + (fs.map (fun f => 10000*f.staticMass)).sum + 1 ≤ _
  have hf : fs.length = vs.length := List.length_map _
  have hv : vs.length = Fintype.card {v : N.Site // cell v = c} := siteList_length N cell c siteID
  omega

/-- All original natural fields in the serialized directory, including headers of
empty boxes, meet the bound. -/
theorem directory_rawFields (b wires U : ℕ) (h8 : 8 ≤ U) (hb : b ≤ U) (hw : wires ≤ U)
    (hs : stride N cell c ≤ U) (hv : Fintype.card {v : N.Site // cell v = c} ≤ U)
    (deg : ∀ v : {v : N.Site // cell v = c}, Fintype.card (CellBox.Lane N v.val) ≤ 3)
    (hr : ∀ v, (rules v).reportBound U) :
    Packet.RawFields (directory N cell c siteID edgeID portID rules b) wires U := by
  refine ⟨hw,by simp [directory]; omega,?_,?_,?_⟩
  · intro fs hfs
    simp only [directory,List.mem_singleton] at hfs
    subst fs
    refine ⟨by simpa only [factors,List.length_map,siteList_length] using hv,?_⟩
    intro f hf
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hf
    exact rule_factorFields N cell c edgeID portID v (Fintype.equivFin _) (deg v) h8 hs (rules v) (hr v)
  · intro rec hrec
    simp only [directory,List.mem_singleton] at hrec
    subst rec
    exact ⟨trivial,Nat.zero_le _,Nat.zero_le _,hb,hs⟩
  · simp [directory]

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWordCircuit

/-! # Batched final relocation of frozen public site words

The two tag bits select the site's bit prefix, its merged box ordinal, or zero.
One checked binary addition writes the final ABI word. Stable named-site lookups
supply both prefixes even when many stored rows belong to the same moved site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Word ParseBatchSort VPVNP.VerifierNetwork PackedHistogram
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

/-- Fixed binary tag representation for a frozen site word. -/
def Kind.flag (k : Kind) (bit : Bool) : Bool :=
  match k, bit with
  | .bitAddress,false | .boxID,true => true
  | _,_ => false

/-- The three word inputs followed by the two relocation flags. -/
abbrev RelocInput (w : ℕ) := (Fin 3 × Fin w) ⊕ Bool

private def pick {w : ℕ} (j : Fin w ⊕ Fin w) : Expr (RelocInput w) :=
  match j with
  | .inl i => .input (.inl (0,i))
  | .inr i => mux (.input (.inr false)) (.input (.inl (1,i)))
      (mux (.input (.inr true)) (.input (.inl (2,i))) (.const false))

/-- Local relocation circuit, without any inspection of the original one-copy tables. -/
noncomputable def relocFrame (w : ℕ) : Frame (RelocInput w) (Fin w) :=
  let flags := (Frame.initial (id : RelocInput w → _)).step pick
  let words := flags.select (fun i : Bool × Fin w => if i.1 then .inr i.2 else .inl i.2)
  (WidthExpr.frame w (.binary .add (.field false) (.field true))).subst words

private theorem zero_value {w : ℕ} : value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa only [value,Bool.toNat_false,zero_mul,zero_add] using ih

/-- Execution returns the designated relocated word and respects leading zeroes. -/
theorem relocFrame_value (w : ℕ) (x : RelocInput w → Bool) (k : Kind) (tag : ∀ b, x (.inr b) = k.flag b)
    (fit : k.move (value (fun j => x (.inl (1,j)))) (value (fun j => x (.inl (2,j))))
      (value (fun j => x (.inl (0,j)))) < 2^w) :
    value ((relocFrame w).eval x) =
      k.move (value (fun j => x (.inl (1,j)))) (value (fun j => x (.inl (2,j))))
        (value (fun j => x (.inl (0,j)))) := by
  let initial := (Frame.initial (id : RelocInput w → _)).step pick
  let words := initial.select (fun i : Bool × Fin w => if i.1 then .inr i.2 else .inl i.2)
  let a (b : Bool) := value (fun j => words.eval x (b,j))
  let expr : WidthExpr Bool := .binary .add (.field false) (.field true)
  have hd : a true + a false = k.move (value (fun j => x (.inl (1,j)))) (value (fun j => x (.inl (2,j))))
        (value (fun j => x (.inl (0,j)))) := by
    cases k <;> simp [a,words,initial,pick,StatementCircuit.Expr.eval,mux_eval,tag,Kind.flag,Kind.move,zero_value]
  have hfits : expr.Fits w a := ⟨value_lt _,value_lt _,by change a false + a true < 2^w; rw [Nat.add_comm,hd]; exact fit⟩
  have hw : (relocFrame w).eval x = (expr.frame w).eval (words.eval x) :=
    funext fun i => Frame.subst_eval _ _ _ _
  rw [hw, expr.frame_value w _ hfits]
  exact (Nat.add_comm _ _).trans hd

/-- Relocating one word costs a quadratic number of elementary gates. -/
theorem relocFrame_size (w : ℕ) : (relocFrame w).size ≤ 400*(w+1)^2 := by
  let flags := (Frame.initial (id : RelocInput w → _)).step pick
  have hp (j : Fin w ⊕ Fin w) : (pick j).size ≤ 20 := by
    cases j <;> simp [pick,mux,StatementCircuit.Expr.size]
  have hs := Frame.step_size_le (Frame.initial (id : RelocInput w → _)) pick 20 hp
  have ha := (WidthExpr.binary .add (.field false) (.field true)).frame_size w
  simp only [Frame.initial_size,Fintype.card_sum,Fintype.card_fin,zero_add] at hs
  simp only [WidthExpr.nodes] at ha
  simp only [relocFrame,Frame.subst_size,Frame.select_size]
  nlinarith

/-- Read both true site prefixes, relocate each marked word and preserve its row position.
The two lookup circuits and the local arithmetic have explicit finite gate counts. -/
theorem exists_relocatedWords {S Q σ : Type*} [Fintype S] [Fintype Q] [Fintype σ] {k w : ℕ}
    (index : S ↪ Fin (2^k)) (owner : Q → Fin k → σ) (payload : Q → Fin w → σ) (tag : Q → Bool → σ)
    (siteOffset boxOffset : S → Fin w → σ) :
    let lookup := fun (offset : S → Fin w → σ) =>
      PackedLookup.lookup (layout S Q) index (fun s i => .input (offset s i)) (fun q j => .input (owner q j))
    ∃ f : Frame σ (Q × Fin w),
      f.size ≤ (lookup siteOffset).size + (lookup boxOffset).size + 1 + Fintype.card Q*(400*(w+1)^2) ∧
      ∀ (x : σ → Bool) (q : Q) (s : S) (kind : Kind),
        value (x ∘ owner q) = (index s).val → (∀ b, x (tag q b) = kind.flag b) →
        let moved := kind.move (value (x ∘ siteOffset s)) (value (x ∘ boxOffset s)) (value (x ∘ payload q))
        moved < 2^w → value (fun j => f.eval x (q,j)) = moved := by
  intro lookup
  let both := Crossing.parallelFrame (lookup siteOffset) (lookup boxOffset)
  let pins (q : Q) : RelocInput w → σ ⊕ ((Q × Fin w) ⊕ (Q × Fin w))
    | .inl (f,i) => ![Sum.inl (payload q i),Sum.inr (.inl (q,i)),Sum.inr (.inr (q,i))] f
    | .inr b => .inl (tag q b)
  let one (q : Q) := (relocFrame w).subst (Frame.initial (pins q))
  obtain ⟨joint,hj,he⟩ := Crossing.exists_parallelFrames one
  let result := (joint.select fun i : Q × Fin w => ⟨i.1,i.2⟩).subst both.withInput
  refine ⟨result,?_,?_⟩
  · have hl (q : Q) : (one q).size ≤ 400*(w+1)^2 := by simpa [one] using relocFrame_size w
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun q _ => hl q)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at hsum
    simp only [result,Frame.subst_size,Frame.select_size,Frame.withInput_size,both,Crossing.parallelFrame_size]
    omega
  · intro x q s kind howner htag moved hfit
    let z := (Frame.initial (pins q)).eval (both.withInput.eval x)
    have hv (offset : S → Fin w → σ) : value (fun j => (lookup offset).eval x (q,j)) = value (x ∘ offset s) :=
      PackedLookup.lookup_value _ _ _ _ _ _ _ howner
    have hs : value (fun j => z (.inl (1,j))) = value (x ∘ siteOffset s) := by
      simpa [z,pins,both] using hv siteOffset
    have hb : value (fun j => z (.inl (2,j))) = value (x ∘ boxOffset s) := by
      simpa [z,pins,both] using hv boxOffset
    have hp : value (fun j => z (.inl (0,j))) = value (x ∘ payload q) := by simp [z,pins,Function.comp_def]
    have ht (b : Bool) : z (.inr b) = kind.flag b := by simpa [z,pins] using htag b
    have hfit' : kind.move (value (fun j => z (.inl (1,j)))) (value (fun j => z (.inl (2,j))))
      (value (fun j => z (.inl (0,j)))) < 2^w := by rwa [hs,hb,hp]
    have out : (fun j => result.eval x (q,j)) = (relocFrame w).eval z := by
      funext j
      simp [result,he,one,z]
    rw [out,relocFrame_value w z kind ht hfit',hs,hb,hp]

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteSewnFieldRuns

/-! # Consecutive zero and equality intervals for exterior port sewing

A partial map of old lanes to new source lanes determines a zero clamp or
an equality at every old bit. A maximal consecutive interval with constant
translation uses a single sparse record, including a contiguous interval
of unoccupied lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open scoped Classical

/-- One interval of the old incidence word, either copied with unit stride
from a new public interval or pinned to zero throughout. -/
structure Interval where
  /-- First occupied lane in the predecessor word. -/
  oldStart : ℕ
  /-- Number of consecutive old lanes represented by this descriptor. -/
  width : ℕ
  /-- First new source lane, or a zero clamp for this entire interval. -/
  source : Option ℕ

/-- The interval descriptions really cover the complete partial input map. -/
structure Covers {old next : ℕ} (runs : List Interval) (read : Fin old → Option (Fin next)) : Prop where
  oldFit : ∀ p ∈ runs, p.oldStart+p.width ≤ old
  newFit : ∀ p ∈ runs, ∀ j, p.source = some j → j+p.width ≤ next
  agrees : ∀ p ∈ runs, ∀ i < p.width, ∀ k : Fin old, k.val = p.oldStart+i →
    (read k).map Fin.val = p.source.map (·+i)
  covers : ∀ k : Fin old, ∃ p ∈ runs, ∃ i < p.width, k.val = p.oldStart+i

private def start {α : Type*} [DecidableEq α] (label : ℕ → α) : ℕ → ℕ
  | 0 => 0
  | j+1 => if label (j+1) = label j then start label j else j+1

private theorem start_le {α : Type*} [DecidableEq α] (label : ℕ → α) (k : ℕ) : start label k ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih => unfold start; split <;> omega

private theorem start_mono {α : Type*} [DecidableEq α] (label : ℕ → α) : Monotone (start label) := by
  apply monotone_nat_of_le_succ
  intro k
  have h := start_le label k
  rw [start]
  split <;> omega

private theorem start_idem {α : Type*} [DecidableEq α] (label : ℕ → α) (k : ℕ) :
    start label (start label k) = start label k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases h : label (k+1) = label k
    · simpa only [start,h,ite_true] using ih
    · simp only [start,h,ite_false]

private theorem label_start {α : Type*} [DecidableEq α] (label : ℕ → α) (k : ℕ) :
    label k = label (start label k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases h : label (k+1) = label k
    · simpa only [start,h,ite_true] using ih
    · simp only [start,h,ite_false]

private def slope {old next : ℕ} (read : Fin old → Option (Fin next)) (k : ℕ) : Option ℤ :=
  if h : k < old then (read ⟨k,h⟩).map (fun j => (j.val : ℤ)-k) else none

private def runStart {old next : ℕ} (read : Fin old → Option (Fin next)) (k : Fin old) : Fin old :=
  ⟨start (slope read) k.val,(start_le _ k.val).trans_lt k.isLt⟩

private def interval {old next : ℕ} (read : Fin old → Option (Fin next)) (k : Fin old) : Interval :=
  ⟨(runStart read k).val,k.val+1-(runStart read k).val,(read (runStart read k)).map Fin.val⟩

/-- Exactly the final lane of each maximal consecutive constant translation
contributes a row, in increasing order of that lane. Zero-clamped runs have a single absent translation. -/
noncomputable def intervals {old next : ℕ} (read : Fin old → Option (Fin next)) : List Interval :=
  ((Finset.univ.filter (fun k : Fin old => ∀ j : Fin old, runStart read j = runStart read k → j ≤ k)).sort).map
    (interval read)

private theorem interval_agrees {old next : ℕ} (read : Fin old → Option (Fin next)) (last : Fin old)
    (i : ℕ) (hi : i < (interval read last).width) (k : Fin old) (hk : k.val = (interval read last).oldStart+i) :
    (read k).map Fin.val = (interval read last).source.map (·+i) := by
  let l := runStart read last
  have hl : l.val ≤ last.val := start_le _ _
  change i < last.val+1-l.val at hi
  change k.val = l.val+i at hk
  have hkey : start (slope read) k.val = l.val := by
    apply le_antisymm
    · exact start_mono (slope read) (by omega : k.val ≤ last.val)
    · calc
        l.val = start (slope read) l.val := (start_idem (slope read) last.val).symm
        _ ≤ start (slope read) k.val := start_mono (slope read) (by omega : l.val ≤ k.val)
  have lab := label_start (slope read) k.val
  rw [hkey] at lab
  simp only [slope,k.isLt,l.isLt,dite_true,Fin.eta] at lab
  change (read k).map Fin.val = ((read l).map Fin.val).map (·+i)
  cases ha : read k <;> cases hb : read l <;> simp_all [Option.map_some,Option.map_none]
  omega

/-- The maximal intervals are a complete in-bounds cover of the actual
partial lane map, for all widths including zero. -/
theorem intervals_cover {old next : ℕ} (read : Fin old → Option (Fin next)) : Covers (intervals read) read := by
  have getLast (p : Interval) (hp : p ∈ intervals read) : ∃ j : Fin old, interval read j = p := by
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hp
    exact ⟨j,hj⟩
  constructor
  · intro p hp
    obtain ⟨j,rfl⟩ := getLast p hp
    have h := start_le (slope read) j.val
    have hb := j.isLt
    simp only [interval,runStart]
    omega
  · intro p hp z hz
    obtain ⟨j,rfl⟩ := getLast p hp
    let l := runStart read j
    have hl : l.val ≤ j.val := start_le _ _
    have q := interval_agrees read j (j.val-l.val) (by change j.val-l.val < j.val+1-l.val; omega)
      j (by change j.val=l.val+(j.val-l.val); omega)
    rw [hz] at q
    cases hj : read j with
    | none => simp [hj] at q
    | some a =>
      simp [hj] at q
      have ha := a.isLt
      change z+(j.val+1-l.val) ≤ next
      omega
  · intro p hp
    obtain ⟨j,rfl⟩ := getLast p hp
    exact interval_agrees read j
  · intro k
    let members := Finset.univ.filter (fun j : Fin old => runStart read j = runStart read k)
    have hk : k ∈ members := by simp [members]
    let last := members.max' ⟨k,hk⟩
    have same : runStart read last = runStart read k := (Finset.mem_filter.mp (members.max'_mem ⟨k,hk⟩)).2
    have lastMem : interval read last ∈ intervals read := by
      apply List.mem_map.mpr
      refine ⟨last,(Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩),rfl⟩
      intro j hj
      exact members.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.trans same⟩)
    have hk' : k.val ≤ last.val := members.le_max' k hk
    have hl : (runStart read last).val ≤ k.val := same ▸ start_le (slope read) k.val
    refine ⟨interval read last,lastMem,k.val-(runStart read last).val,?_,?_⟩
    · change k.val-(runStart read last).val < last.val+1-(runStart read last).val
      omega
    · exact (Nat.add_sub_of_le hl).symm

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end
