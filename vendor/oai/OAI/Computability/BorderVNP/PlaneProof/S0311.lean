module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0300
public import OAI.Computability.BorderVNP.PlaneProof.S0259
public import OAI.Computability.BorderVNP.PlaneProof.S0226
public import OAI.Computability.BorderVNP.PlaneProof.S0301
public import OAI.Computability.BorderVNP.PlaneProof.S0292
public import OAI.Computability.BorderVNP.PlaneProof.S0110
public import OAI.Computability.BorderVNP.PlaneProof.S0199
public import OAI.Computability.BorderVNP.PlaneProof.S0298
public import OAI.Computability.BorderVNP.PlaneProof.S0272
public import OAI.Computability.BorderVNP.PlaneProof.S0186

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenEnrichedRecordClosure

/-!
# Per-tile record bounds for named dense saves

The installed histogram determines the prior and payload fields of its
successor before any program-wide traversal is chosen. Sorting the result
under the actual destination cable names preserves these fields and their
charges on each tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Packing
open scoped Classical BorderVNP.Epoch.Cube

namespace Stage

variable {D m k d d' V E C : ℕ} [NeZero D] {K : Type*} [Field K]
    {B P : Type} [Fintype B] [Fintype P] {bits : P → ℕ}
    {child : Fin k → PlacedPack D P bits K (Cube D) d} (s : Stage m B d' child)
    (e : PaidIdentity K D m) (hist : s.Index e) (dir : Directory (s.result e hist) V E)

/-- The record fields actually sewn from the children and saved under the
selected destination cable directory. -/
noncomputable def namedSaveFields (data : ∀ i, RecordData (child i).pack.layout) :
    RecordData ((s.result e hist).dense dir.cables).pack.layout where
  prior := s.resultPrior e hist (fun i => (data i).prior)
  payload := s.resultPayload e hist (fun i => (data i).payload)

/-- Both record modes preserve the stage's factor under its named dense save.
The bound holds for the specific sewn fields, including every retained prior
record and private payload charged by the selected histogram. -/
theorem namedSaveFields_within (cert : s.RecordFactor e C) (ex : Bool) (T : ℕ)
    (data : ∀ i, RecordData (child i).pack.layout) (old : ∀ i, RecordsWithin (child i) (data i) ex T) :
    RecordsWithin ((s.result e hist).dense dir.cables) (s.namedSaveFields e hist dir data) ex (C*k*T) := by
  let out := s.result e hist
  let prior := s.resultPrior e hist (fun i => (data i).prior)
  let payload := s.resultPayload e hist (fun i => (data i).payload)
  have bounded := cert hist ex (fun i => (data i).prior) (fun i => (data i).payload) (T-1) (fun i t => by
    have ht := old i t
    change localRecords (child i).pack.layout ex _ _ (fun v => productAddress d ((child i).site v) = t) ≤ T-1
    omega)
  have hc : C*k*(1+(T-1)) = C*k*T := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk]
    · have ht := old ⟨0,hk⟩ 1
      have : 1+(T-1) = T := by omega
      rw [this]
  intro t
  let test (v : out.pack.layout.Site) := productAddress d' (out.site v) = t
  have he := Names.localRecords_denseLayout out.pack.layout dir.cables ex prior payload test
  exact (congrArg (1+·) he).le.trans ((bounded t).trans_eq hc)

/-- Existence form of the local record invariant for arbitrary admissible
children and the literal destination directory selected at this histogram. -/
theorem namedSave_records (cert : s.RecordFactor e C) (ex : Bool) (T : ℕ)
    (old : ∀ i, ∃ data, RecordsWithin (child i) data ex T) :
    ∃ data, RecordsWithin ((s.result e hist).dense dir.cables) data ex (C*k*T) := by
  choose data within using old
  exact ⟨_,s.namedSaveFields_within e hist dir cert ex T data within⟩

end Stage

/-- Expanded records over the true product tiles pay for every occupied cable
bit. This bound applies also to uncharged and zero-width cables. -/
theorem widths_of_recordsWithin {D lev cap : ℕ} {P I : Type} [Fintype P] [Fintype I]
    {bits : P → ℕ} {K : Type*} (p : PlacedPack D P bits K I lev) (data : RecordData p.pack.layout)
    (within : RecordsWithin p data true cap) :
    (∑ c, p.pack.layout.width c) ≤ Fintype.card (I → Deck (lev+1))*cap :=
  PublicCapacity.totalWidth_le_records p.pack.layout (fun v => productAddress lev (p.site v))
    data.prior data.payload cap fun t => (Nat.le_add_left _ 1).trans (within t)

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicDenseReceiptTransport

/-! # Passing the same physical labels and raw wires to the circuit depth -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Cover Cover.Frame Cover.AddressCircuit Crossing Epoch Catalog PreparedBins
open PublicSegments PublicRelative PackMotions Packing Hecke PublicPopulation PublicDirectory DirectoryCircuit StaticRows
open scoped Classical BorderVNP.Epoch.Cube

/-- Reading a classified table at an equal depth preserves its chosen lifts and kinds. -/
theorem physical_atLevel {D q copies V E k w a b : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D) {Data P : Type} {bits : P → ℕ} {K : Type*}
    (field : FieldBit (↥S) (Cube D) a → Data) (input : Fin copies → Pack D P bits K)
    (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) a) (L : Labels B input active sites)
    (slot : (parallelPacks input).layout.Edge ↪ Fin E) (x : Classified Data (↥B.types) V E k w → Bool)
    (ha : 0<a) (level : a=b) (read : PhysicalReads B enum ha field input active sites L slot x) :
    PhysicalReads B enum (by omega) (fieldAtLevel level field) input active (fun i v => levelCast level (sites i v))
      (Labels.transport B L level) slot x := by
  cases level
  exact read

/-- Two rewritings of the integer depth compose to one direct rewiring. -/
theorem fieldAtLevel_trans {Site I Data : Type*} {a b c : ℕ} (ab : a=b) (bc : b=c)
    (field : FieldBit Site I a → Data) : fieldAtLevel bc (fieldAtLevel ab field) = fieldAtLevel (ab.trans bc) field := by
  cases ab; cases bc; rfl

/-- Cast the classified data of the actual child packs into the stage's input
level expression without changing any semantic cable tag or stable row. -/
theorem child_reads_atLevel {D q n lev d copies V E w : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D) {Data P : Type} {bits : P → ℕ} {K : Type*}
    (field : FieldBit (↥S) (Cube D) (lev+2*n+1) → Data) (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (slot : (parallelPacks fun i => (child i).pack).layout.Edge ↪ Fin E)
    (y : Classified Data (↥B.types) V E w w → Bool)
    (hd : 1 ≤ d) (level : lev+1=d+2*n)
    (read : PhysicalReads B enum (by omega) (fieldAtLevel (Nat.add_right_comm lev (2*n) 1) field)
      (fun i => (child i).pack) (fun i => (child i).active) (childSites child) L slot y) :
    let hl := congrArg (·+2*n) level
    PhysicalReads B enum (by omega) (fieldAtLevel (show lev+2*n+1=d+2*n+2*n by omega) field)
      (fun i => (child i).pack) (fun i => (child i).active) (fun i v => levelCast hl (childSites child i v))
      (Labels.transport B L hl) slot y := by
  intro hl
  have h := physical_atLevel B enum _ _ _ _ L slot y (by omega) hl read
  rw [fieldAtLevel_trans] at h
  exact h

/-- Reindexing every absolute seed by its equal quotient depth preserves the
numeric population, the physical code, and the padding source pointer. -/
theorem ready_atLevel {D m V E seeds k w a b : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    {σ T P : Type} {bits : P → ℕ} (level : a=b) (p : Pins (Fin E) σ k w) (col : Columns σ E D w)
    (code : ((Cube D → Deck b) × T) ↪ Fin (2^k)) (seed : ((Cube D → Deck b) × T) ≃ Fin seeds)
    (N : Pack D P bits K) (bin : N.layout.Edge → Option ((Cube D → Deck a) × T))
    (old : N.layout.Site ↪ Fin V) (slot : N.layout.Edge ↪ Fin E) (dummy : Fin E → N.layout.Site)
    (x : σ → Bool) (r : Ready e p col code seed N (fun z => (bin z).map (seedLevel level))
      (fun _ => true) old slot (nextDummy e N slot dummy seed) x) :
    Ready e p col ((seedLevel level).toEmbedding.trans code) ((seedLevel level).trans seed) N bin
      (fun _ => true) old slot (nextDummy e N slot dummy ((seedLevel level).trans seed)) x := by
  cases level
  simpa [seedLevel] using r

/-- The moved-bin computation at the numerical level sends every genuine
physical tag through the same finite seed equivalence. -/
theorem tags_atLevel {D copies a b n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)
    (level : a=b) {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (active : ∀ i, (input i).layout.Edge → Bool) (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (a+2*n))
    (L : Labels B input active sites) (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) a n) :
    let L' := Labels.transport B L (congrArg (·+2*n) level)
    let pick := fun i => sampledChoice index (ω i)
    jointBin input (B.tag (d := b) input active L'.kind L'.lift)
      (fun i => ((index (pick i)).1,(index (pick i)).2,fun j => deckCast level ((ω i).2.2 j))) =
      fun z => ((jointBin input (B.tag (d := a) input active L.kind L.lift) ω) z).map (seedLevel level) := by
  cases level
  intro L' pick
  have h : (fun i => ((index (pick i)).1,(index (pick i)).2,fun j => deckCast rfl ((ω i).2.2 j))) = ω := by
    funext i
    rw [show index (pick i) = ((ω i).1,(ω i).2.1) from index.apply_symm_apply _]
    rfl
  rw [h]
  funext z
  change (jointBin input (B.tag input active L.kind L.lift) ω z) =
    (jointBin input (B.tag input active L.kind L.lift) ω z).map _
  cases jointBin input (B.tag input active L.kind L.lift) ω z <;> rfl

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicSelectedFrontCost

/-!
# Descriptor-linear gate cost of the complete physical selection circuit

At positive cover depth the input payload, field width and sort-key width
are polynomial in the logarithm of the expanded size and tile count. The
merged rows and the tile histograms enter only through a single linear factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative.FrontCosts

private theorem lane_term {X R Y W e p : ℕ} (a : ℕ) (hx : X ≤ R) (hy : Y ≤ W) (hW : 1 ≤ W) (hp : p ≤ e) :
    X*a*Y^p ≤ (R*W^e)*a := by
  calc
    _ ≤ R*a*W^e := Nat.mul_le_mul (Nat.mul_le_mul_right a hx)
      ((Nat.pow_le_pow_left hy _).trans (Nat.pow_le_pow_right hW hp))
    _ = _ := by ac_rfl

private theorem bound_width (a : FrontCosts) (k V E w data kinds q l n vol T W : ℕ)
    (hw : w+1 ≤ W) (hs : Nat.clog 2 (k*V+2*(k*E))+w+data+1 ≤ W)
    (hr : l+2*n+1 ≤ W) (ht : Nat.clog 2 (T+vol+2)+1 ≤ W) (hsel : l+w+1 ≤ W) :
    let R := k*V+2*(k*E)+k*(vol+1)+1
    let e := 3+a.readerDegree+a.histogramDegree+a.selectorDegree+a.inverseDegree
    a.bound k V E w data kinds q l n vol T ≤
      (R*W^e)*(909+2*kinds+a.reader+a.histogram+a.selector+q*a.inverse) := by
  intro R e
  let U := R*W^e
  have he : 1 ≤ W := by omega
  have hR : 1 ≤ R := by dsimp [R]; omega
  have hU : R ≤ U := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ he)
  have hrow : k*E ≤ R := by dsimp [R]; omega
  have hsite : k*V+2*(k*E)+1 ≤ R := by dsimp [R]; omega
  have hh : k*E+k*(vol+1) ≤ R := by dsimp [R]; omega
  have hk : k ≤ R := by dsimp [R]; rw [Nat.mul_add,Nat.mul_one]; omega
  have hv : k*vol ≤ R := by dsimp [R]; rw [Nat.mul_add,Nat.mul_one]; omega
  have c₂ := lane_term 600 hrow hw he (show 2 ≤ e by dsimp [e]; omega)
  have c₃ := lane_term 300 hsite hs he (show 3 ≤ e by dsimp [e]; omega)
  have cR := lane_term a.reader hrow hr he (show a.readerDegree ≤ e by dsimp [e]; omega)
  have cH := lane_term a.histogram hh ht he (show a.histogramDegree ≤ e by dsimp [e]; omega)
  have cS := lane_term a.selector hv hsel he (show a.selectorDegree ≤ e by dsimp [e]; omega)
  have cI := lane_term (q*a.inverse) hk ((by omega : l+1 ≤ l+2*n+1).trans hr) he
    (show a.inverseDegree ≤ e by dsimp [e]; omega)
  have cK := Nat.mul_le_mul_right (2*kinds+3) (hrow.trans hU)
  have h1 := hR.trans hU
  have hfan := hk.trans hU
  change a.bound k V E w data kinds q l n vol T ≤ U*_
  dsimp only [bound]
  change _ ≤ U*_ at c₂ c₃ cR cH cS cI cK
  nlinarith only [c₂,c₃,cR,cH,cS,cI,cK,h1,hfan]

/-- One copy of each merged site/cable and one tile-volume per child,
multiplied by a polynomial in the bit length of the expanded size. The
coefficients precede the tree fan-in, cover depth and row capacities. -/
theorem bound_le (a : FrontCosts) (kinds q n G g : ℕ) :
    ∃ A p : ℕ, ∀ (k V E w data l vol T : ℕ), k*V ≤ T → k*E ≤ T → w ≤ Nat.clog 2 (T+1) →
      l ≤ Nat.clog 2 vol+2 → data ≤ G*(l+2*n+1)^g →
      a.bound k V E w data kinds q l n vol T ≤
        (k*V+2*(k*E)+k*(vol+1)+1)*A*(Nat.clog 2 (T+vol+2)+1)^p := by
  let M := G*(3+2*n)^g+2*n+8
  let e := 3+a.readerDegree+a.histogramDegree+a.selectorDegree+a.inverseDegree
  let C := 909+2*kinds+a.reader+a.histogram+a.selector+q*a.inverse
  refine ⟨M^e*C,(g+1)*e,?_⟩
  intro k V E w data l vol T sites rows width depth payload
  let L := Nat.clog 2 (T+vol+2)+1
  have hL : 1 ≤ L := Nat.le_add_left _ _
  have power : L ≤ L^(g+1) := by simpa only [pow_one] using Nat.pow_le_pow_right hL (by omega : 1 ≤ g+1)
  have hword : w ≤ L := width.trans ((Nat.clog_mono_right 2 (by omega : T+1 ≤ T+vol+2)).trans (Nat.le_succ _))
  have hsort : Nat.clog 2 (k*V+2*(k*E)) ≤ L+2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have padded : k*V+2*(k*E) ≤ (T+vol+2)*2^2 := by omega
    exact padded.trans (Nat.mul_le_mul_right _ ((Nat.le_pow_clog (by decide) (T+vol+2)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))))
  have logvol := Nat.clog_mono_right 2 (by omega : vol ≤ T+vol+2)
  have hdep : l ≤ 3*L := by dsimp [L]; omega
  have hn := Nat.le_mul_of_pos_right (2*n) hL
  have hdeep : l+2*n+1 ≤ (3+2*n)*L := by
    dsimp [L] at hL hdep hn ⊢
    rw [Nat.add_mul]
    omega
  have hd : data ≤ (G*(3+2*n)^g)*L^(g+1) := calc
    _ ≤ G*((3+2*n)*L)^g := payload.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdeep _))
    _ = (G*(3+2*n)^g)*L^g := by rw [mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (Nat.le_succ _))
  let W := M*L^(g+1)
  have hW : (G*(3+2*n)^g)*L^(g+1) + 2*n*L^(g+1) + 8*L^(g+1) = W := by simp [W,M,Nat.add_mul]
  have hn' := Nat.le_mul_of_pos_right (2*n) (hL.trans power)
  have h := bound_width a k V E w data kinds q l n vol T W (by omega) (by omega)
    (by omega) (by change L ≤ W; omega) (by omega)
  refine h.trans_eq ?_
  change (_*(M*L^(g+1))^e)*C = _*(M^e*C)*L^((g+1)*e)
  rw [mul_pow,← pow_mul]
  ring

end Shortening.PublicRelative.FrontCosts

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistorySubdivisionSites

/-! # All actual geometric site rows of the geodesically subdivided pack -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicRelative Shortening.Catalog
open Crossing Cover Cover.AddressCircuit Epoch StackFrame RationalHitting
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type} [Fintype I] {q : ℕ} (enum : Fin q ≃ I) {L h : ℝ}

/-- A missing hop key denotes the original site. A present key identifies the
end of the preceding subdivision hop. -/
private noncomputable def template : Option (Hop I L h) → HyperbolicHost I
  | none => productOrigin I
  | some t => hopPosition t 1

set_option maxHeartbeats 1200000 in
/-- The entire next geometric site table comes from one shared lookup of the
source origins, followed by the finite move-template translation per reserved site.
Both the tile and the relative type are the canonical descriptors of the exact
placed pack used by the analytic shortening argument. -/
theorem subdivision_sites (hh : 0 < h) :
    let S := SiteRoutes.startingSites I L h
    let extra := ⌈L/h⌉₊
    ∃ C e : ℕ, ∀ (d : ℕ) (s : Shape) (w : ℕ) (fit : s.sites ≤ 2^w),
      ∃ f : Frame (Pins (allowedMoves I L) q (d+1) s.sites s.edges w)
        (Fin (s.subdivide extra).sites × (ProductSlots q (d+1) ⊕ ↥S)),
        f.size ≤ (endpoints q (d+1) s.sites s.edges w (allowedMoves I L) fit).size + 1 +
          (s.subdivide extra).sites*C*(d+2)^e ∧
        ∀ {D : ℕ} {P : Type} {K : Type*} [CommSemiring K] {bits : P → ℕ} (p : Pack D P bits K)
          (r : SiteRoutes p I d L) (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site) x,
          Ready enum p r row dummy x → ∀ v,
            (fun j => f.eval x ((row.siteRoutes r h).site v,j)) =
              quotientRow enum S d rfl ((r.initialPlacedPack hh).site v) := by
  intro S extra
  obtain ⟨U,u,points⟩ := translatedPoint_frames (M := Option (Hop I L h)) enum S
  let B : TimeBound := .const (Fintype.card (Option (Hop I L h))) + .const (90*q)*TimeBound.variable +
    .const U*TimeBound.variable^u
  obtain ⟨C,e,_,_,hb⟩ := B.growth
  refine ⟨C,e,?_⟩
  intro d s w fit
  let key := siteIndex s.sites s.edges extra
  obtain ⟨geo,hg,ev⟩ := points d template
  let geom (i : Fin (s.subdivide extra).sites) :=
    geo.subst (originFrame (w := w) (key.symm i))
  let endFrame := endpoints q (d+1) s.sites s.edges w (allowedMoves I L) fit
  obtain ⟨all,hs,he⟩ := exists_parallelFrames (out := fun _ : Fin (s.subdivide extra).sites => ProductSlots q (d+1) ⊕ ↥S) geom
  let f := (all.select fun ij : Fin (s.subdivide extra).sites × (ProductSlots q (d+1) ⊕ ↥S) => ⟨ij.1,ij.2⟩).subst endFrame
  refine ⟨f,?_,?_⟩
  · have hrow (i : Fin (s.subdivide extra).sites) : (geom i).size ≤ C*(d+2)^e := by
      have hw := originFrame_size (I := I) (q := q) (d := d) (w := w) (key.symm i)
      have hcard : Fintype.card (Option (Hop I L h) ⊕ ProductSlots q (d+1)) =
          Fintype.card (Option (Hop I L h)) + 90*q*(d+2) := by
        rw [Fintype.card_sum]; simp [ProductSlots,Slots,OAI.Computability.BorderVNP.Cover.AddressCircuit.width]; ring
      rw [hcard] at hw
      have h := hb (d+2) (by omega)
      simp only [B,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,TimeBound.eval_variable,TimeBound.eval_const] at h
      simpa only [geom,Frame.subst_size] using (Nat.add_le_add hw hg).trans h
    have htotal := hs.trans (Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => hrow i)) 1)
    simp only [f,Frame.subst_size,Frame.select_size]
    simpa [endFrame,Nat.mul_assoc,Nat.add_assoc] using Nat.add_le_add_left htotal endFrame.size
  · intro D P K _ bits p r row dummy x ready v
    have cell (i : Fin (s.subdivide extra).sites) (j : ProductSlots q (d+1) ⊕ ↥S) :
        f.eval x (i,j) = geo.eval ((originFrame (key.symm i)).eval (endFrame.eval x)) j := by
      simp only [f,Frame.subst_eval,Frame.select_eval,he,geom]
    rcases v with v | ⟨edge,j⟩
    · have hi : key.symm ((row.siteRoutes r h).site (.inl v)) = .inl (row.site v) := by
        have hk : (row.siteRoutes r h).site (.inl v) = key (.inl (row.site v)) := Fin.ext rfl
        exact (congrArg key.symm hk).trans (key.symm_apply_apply _)
      funext z
      rw [cell,hi,originFrame_old enum p r row dummy ready fit v]
      exact congrFun (ev none (r.origin v)) z
    · have ha : r.active edge := by
        by_contra hn
        have bound := j.isLt
        simp [SiteRoutes.routes,hn] at bound
      let j' : Fin extra := j.castLE (Rows.route_interior_le r h edge)
      have hi : key.symm ((row.siteRoutes r h).site (.inr ⟨edge,j⟩)) = .inr (row.edge edge,j') := by
        have hk : (row.siteRoutes r h).site (.inr ⟨edge,j⟩) = key (.inr (row.edge edge,j')) := Fin.ext rfl
        exact (congrArg key.symm hk).trans (key.symm_apply_apply _)
      let t : Hop I L h := (r.step edge ha,⟨j.val,r.hop_index ha j.castSucc⟩)
      funext z
      rw [cell,hi,originFrame_inner enum p r row dummy ready fit ha j']
      exact (congrFun (ev (some t) (r.origin (p.layout.src edge))) z).trans
        (congrArg (fun y => quotientRow enum S d rfl y z) (r.physical_equality ha j).symm)

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistorySubdivisionHoles

/-! # Vacant stripe rows of the geometric subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicEndpoints Crossing Cover Cover.AddressCircuit Epoch Packing.Names
open ParseBatchSort
open scoped Classical

variable {D q d w : ℕ} {P : Type*} {K : Type*} [CommSemiring K] {bits : P → ℕ}
    {I : Type*} [Fintype I] {L h : ℝ} (enum : Fin q ≃ I) (p : Pack D P bits K)
    (r : SiteRoutes p I d L) {s : Shape} (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool} (ready : Ready enum p r row dummy x)

include ready in
/-- A stripe slot is occupied exactly when the original wire exists and the slot
is its first hop or it carries an active site motion. -/
theorem stripe_range (i : Fin s.edges) (j : Fin (⌈L/h⌉₊+1)) :
    edgeIndex s.edges ⌈L/h⌉₊ (i,j) ∈ Set.range (row.siteRoutes r h).edge ↔
      i ∈ Set.range row.edge ∧ (j.val=0 ∨ x (.inr (.inl i))=true) := by
  constructor
  · rintro ⟨⟨e,t⟩,ht⟩
    have he := (edgeIndex s.edges ⌈L/h⌉₊).injective ((live_edgeIndex p r row e t).symm.trans ht)
    obtain rfl : row.edge e = i := congrArg Prod.fst he
    refine ⟨⟨e,rfl⟩,?_⟩
    rw [ready.active e]
    by_cases ha : r.active e
    · exact Or.inr ha
    · have hv : t.val = j.val := congrArg (fun z => z.2.val) he
      have hi : (r.routes h).interior e = 0 := by simp [SiteRoutes.routes,ha]
      have hlt := t.isLt
      exact Or.inl (by omega)
  · rintro ⟨⟨e,rfl⟩,hj⟩
    rw [ready.active e] at hj
    have fits : j.val < (r.routes h).interior e+1 := by
      rcases hj with hz | ha
      · omega
      · simpa [SiteRoutes.routes,ha] using j.isLt
    let t : Fin ((r.routes h).interior e+1) := ⟨j.val,fits⟩
    exact ⟨⟨e,t⟩,(live_edgeIndex p r row e t).trans (congrArg (edgeIndex _ _) (Prod.ext rfl (Fin.ext rfl)))⟩

private noncomputable def publicName (n : ℕ) : Fin n ≃ Fin n :=
  (Fintype.equivFin (Fin n)).trans (finCongr (Fintype.card_fin n))

/-- A vacant hop refers to the old padded cable's source site. The input
and output padded layouts may use different finite naming permutations. -/
noncomputable def stripeDummy (i : Fin ((⌈L/h⌉₊+1)*s.edges)) : (r.subdivided h).layout.Site :=
  .inl ((layout p.layout row.edge dummy).src (rowSlot (((edgeIndex s.edges ⌈L/h⌉₊).symm (publicName _ i)).1)))

private theorem dummy_site (i : Fin s.edges) (j : Fin (⌈L/h⌉₊+1)) :
    ((row.siteRoutes r h).site (stripeDummy p r row dummy (rowSlot (edgeIndex s.edges ⌈L/h⌉₊ (i,j))))).val =
      (storedSite p.layout row.site row.edge dummy i true).val := by
  have hi : publicName _ (rowSlot (edgeIndex s.edges ⌈L/h⌉₊ (i,j))) = edgeIndex _ _ (i,j) :=
    (publicName _).apply_symm_apply _
  simp only [stripeDummy,hi,Equiv.symm_apply_apply]
  rfl

include ready in
/-- On unused slots both endpoint pointers name the specified dummy site,
and the width and the charge are zero. -/
theorem empty_stripe (i : Fin s.edges) (j : Fin (⌈L/h⌉₊+1))
    (vacant : edgeIndex s.edges ⌈L/h⌉₊ (i,j) ∉ Set.range (row.siteRoutes r h).edge) :
    let key := edgeIndex s.edges ⌈L/h⌉₊ (i,j)
    let f := cableFrame (allowedMoves I L) q (d+1) s.sites s.edges w ⌈L/h⌉₊
    (∀ side, value (fun b => f.eval x (key,.inr (.inr (side,b)))) =
      ((row.siteRoutes r h).site (stripeDummy p r row dummy (rowSlot key))).val) ∧
    value (fun b => f.eval x (key,.inr (.inl b))) = 0 ∧ f.eval x (key,.inl false) = false := by
  intro key f
  have miss := mt (stripe_range enum p r row dummy ready i j).mpr vacant
  have inactive : x (.inr (.inl i)) = false := by
    by_cases hi : i ∈ Set.range row.edge
    · exact Bool.eq_false_iff.mpr (fun h => miss ⟨hi,Or.inr h⟩)
    · exact ready.hole _ hi
  have zeroMiss : j.val=0 → i ∉ Set.range row.edge := fun hz hi => miss ⟨hi,Or.inl hz⟩
  constructor
  · intro side
    rw [cableFrame_pointer,inactive,dummy_site]
    by_cases hz : j.val=0
    · have unused := unused_row p.layout row.edge dummy i (zeroMiss hz)
      simp only [pointer,Bool.false_eq_true,ite_false,hz,ite_true,Pointer.value]
      rw [ready.names.addresses i side]
      cases side with
      | true => rfl
      | false => exact congrArg (fun a => (row.site a).val) (unused.2.1.trans unused.1.symm)
    · simpa [pointer,hz,Pointer.value] using ready.names.addresses i true
  · constructor
    · rw [cableFrame_width,inactive]
      by_cases hz : j.val=0
      · simpa [hz] using (ready.names.widths i).trans (unused_row p.layout row.edge dummy i (zeroMiss hz)).2.2
      · simp [hz]
    · exact (cableFrame_charge x i j).trans inactive

include ready in
/-- The Boolean occupancy flag identifies the exact range of the subdivision row embedding. -/
theorem stripe_present (i : Fin s.edges) (j : Fin (⌈L/h⌉₊+1)) :
    (cableFrame (allowedMoves I L) q (d+1) s.sites s.edges w ⌈L/h⌉₊).eval x
        (edgeIndex s.edges ⌈L/h⌉₊ (i,j),.inl true) = true ↔
      edgeIndex s.edges ⌈L/h⌉₊ (i,j) ∈ Set.range (row.siteRoutes r h).edge := by
  rw [cableFrame_present,stripe_range enum p r row dummy ready]
  by_cases hj : j.val=0
  · simpa [hj] using ready.present i
  · simp only [hj,ite_false,false_or]
    exact ⟨fun ha => ⟨by by_contra hn; simp [ready.hole i hn] at ha,ha⟩,And.right⟩

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalSelection

/-!
# A complete public Boolean pass for the terminal site motion

All motion candidates act on the same stored site and cable rows. A single
minimizer supplies the output motion field, all lower tile addresses, and
the move and charge columns of the site pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Shortening Epoch Epoch.Round Catalog PublicRelative PublicSegments
open PublicEndpoints Crossing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q a m : ℕ} (enum : Fin q ≃ Cube D) (S : Finset (HyperbolicHost (Cube D)))
  (L : ℝ) {u : Fin m → Cover.Frame.SL} (hu : ∀ i, Cover.Frame.Clears (u i) a)

include hu in
private theorem uniformSiteFrames :
    ∃ C k : ℕ, ∀ d (σ : Cube D → Fin m), ∃ f, MovesSite (a := a) enum S (g := u ∘ σ) (d+2) f ∧
      f.size ≤ C*(d+3)^k := by
  choose M b h using fun σ : Cube D → Fin m => site_frames enum S (fun i => hu (σ i))
  refine ⟨Finset.univ.sup M,Finset.univ.sup b,?_⟩
  intro d σ
  obtain ⟨f,hf,hs⟩ := h σ d
  exact ⟨f,hf,hs.trans (Nat.mul_le_mul (Finset.le_sup (Finset.mem_univ σ))
    (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ σ))))⟩

/-- A terminal pass returns the selected motion's one-hot name and the whole route table. -/
abbrev Selected (D m : ℕ) (Move : Type*) (q l V E w : ℕ) :=
  (Cube D → Fin m) ⊕ RouteRows.Pins Move q l V E w

/-- Explicit gate bound before absorbing the fixed motion and move lists into the constant. -/
def selectionCost (Move : Type*) [Fintype Move] (n q Cs ks Cm km d V E w : ℕ) : ℕ :=
  1 + n * (1+V*Cs*(d+3)^ks + 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+90*q*(d+3)+1)^3 +
    (1+E*Cm*(d+3)^km)) + TerminalArgmin.cost Move n q (d+2) V E w

set_option maxHeartbeats 1800000 in
/-- The terminal pass chooses and executes a common minimizing physical motion
using only the prior public descriptor rows. It also returns a readable one-hot
choice for the geometric history, uniformly over all packs and fields. -/
theorem selected_frames (hn : Nonempty (Cube D → Fin m)) :
    ∃ Cs ks Cm km : ℕ, ∀ {Data : Type} [Fintype Data] (d lev : ℕ) (hl : lev+1=d+2+2*a)
      (field : FieldBit (↥S) (Cube D) (lev+1) → Data) (V E w : ℕ), V ≤ 2^w →
      ∃ f : Frame (Input Data V E w) (Selected D m ↥(allowedMoves (Cube D) L) q (d+2) V E w),
        f.size ≤ selectionCost ↥(allowedMoves (Cube D) L) (Fintype.card (Cube D → Fin m)) q Cs ks Cm km d V E w ∧
        ∀ {P : Type} {R : Type*} {bits : P → ℕ} {p : PlacedPack D P bits R (Cube D) lev}
          (dir : Normalized.Directory p V E) (x : Input Data V E w → Bool), dir.Reads S field x →
        let moved (σ : Cube D → Fin m) (v : p.pack.layout.Site) :=
          productMotion (d+2) (Equiv.refl _) (fun i => hu (σ i)) (levelCast hl (p.site v))
        ∃ σ, (∀ τ, terminalScore p.pack (moved σ) p.active ≤ terminalScore p.pack (moved τ) p.active) ∧
          (∀ τ, f.eval x (.inl τ) = decide (τ=σ)) ∧
          CandidateRows enum hl (fun i => hu (σ i)) dir L (f.eval x ∘ Sum.inr) := by
  let Choice := Cube D → Fin m
  let n := Fintype.card Choice
  let order := Fintype.equivFin Choice
  let Move := ↥(allowedMoves (Cube D) L)
  obtain ⟨Cs,ks,hsite⟩ := uniformSiteFrames enum S hu
  obtain ⟨Cm,km,hmove⟩ := move_frames enum L
  refine ⟨Cs,ks,Cm,km,?_⟩
  intro Data _ d lev hl field V E w fit
  let Y := RouteRows.Pins Move q (d+2) V E w
  choose site hsem hsize using fun i : Fin n => hsite d (order.symm i)
  obtain ⟨move,hm,hms⟩ := hmove (d+1)
  choose lane hs hrow using fun i : Fin n =>
    candidate_frames (E := E) enum S hl field (fun k => hu (order.symm i k)) L fit (site i) (hsem i) move hm
  obtain ⟨bank,hbank,he⟩ := exists_parallelFrames (out := fun _ : Fin n => Y) lane
  let table := bank.select (fun j : Fin n × Y => ⟨j.1,j.2⟩)
  obtain ⟨pick,hpick,hbest⟩ := TerminalArgmin.exists_frame Move n q (d+2) V E w
  let f := (pick.subst table).select (Sum.map order id)
  refine ⟨f,?_,?_⟩
  · let M := 1+V*Cs*(d+3)^ks + 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+90*q*(d+3)+1)^3 +
      (1+E*Cm*(d+3)^km)
    have hc : Fintype.card (ProductSlots q (d+2)) = 90*q*(d+3) := by
      simp [ProductSlots,StackFrame.Slots,OAI.Computability.BorderVNP.Cover.AddressCircuit.width]
      ring
    have hLane (i : Fin n) : (lane i).size ≤ M := by
      apply (hs i).trans
      rw [hc]
      have h₁ := Nat.mul_le_mul_left V (hsize i)
      have h₂ := Nat.mul_le_mul_left E hms
      dsimp only [M]
      rw [Nat.mul_assoc V,Nat.mul_assoc E]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left h₁ 1) _) (Nat.add_le_add_left h₂ 1)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hLane i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
    change (pick.subst table).size ≤ _
    rw [Frame.subst_size,show table.size=bank.size from rfl]
    exact Nat.add_le_add (hbank.trans (Nat.add_le_add_left hsum 1)) hpick
  · intro P R bits p dir x hx moved
    let b := table.eval x
    have hr (i : Fin n) : (fun j => b (i,j)) = (lane i).eval x := by
      funext j; exact (Frame.select_eval _ _ _ _).trans (he _ _ _)
    have hz (i : Fin n) : CandidateRows enum hl (fun j => hu (order.symm i j)) dir L (fun j => b (i,j)) :=
      (hr i).symm ▸ hrow i dir x hx
    have hscore (i : Fin n) : TerminalArgmin.score (fun j => b (i,j)) =
        terminalScore p.pack (moved (order.symm i)) p.active := (hz i).score
    have hN : 0 < n := Fintype.card_pos_iff.mpr hn
    obtain ⟨i,hi,hmin⟩ := TerminalArgmin.exists_minimum hN b
    obtain ⟨hflag,hemit⟩ := hbest b
    have row : f.eval x ∘ Sum.inr = fun j => b (i,j) := by
      funext j
      change f.eval x (.inr j) = _
      rw [show f = (pick.subst table).select (Sum.map order id) from rfl,Frame.select_eval,Sum.map_inr,Frame.subst_eval]
      exact hemit i hi j
    refine ⟨order.symm i,?_,?_,row.symm ▸ hz i⟩
    · intro τ
      have h := hmin (order τ)
      simpa only [hscore,Equiv.symm_apply_apply] using h
    · intro τ
      apply Bool.eq_iff_iff.mpr
      rw [show f = (pick.subst table).select (Sum.map order id) from rfl,Frame.select_eval,Sum.map_inl,Frame.subst_eval]
      change pick.eval b (.inl (order τ)) = true ↔ _
      rw [hflag,hi]
      simp [Equiv.eq_symm_apply,eq_comm]

end PackedHistoryCircuit.Terminal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomBoxInterpreter

/-! # The complete local observation of a repeated bottom box

The original immutable factor list may consist of Boolean guards, selected
field positions or signed checks. All use the same one-copy wiring and repeat
layout. The cell reader tests every actual copy and each public incidence row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing CellSparse Inherited BottomReports
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)

/-- An original site with one arbitrary, already staged immutable private box and
one public tie per grouped incidence word. The native box record always has ID zero. -/
noncomputable def bornWith (copies capFine stride : ℕ) (box : List Factor) : Site :=
  ⟨copies*stride,incoming (wide N copies) v,[box],
    [[.box 0 0 copies stride] ++ ties N edges ports v copies capFine stride]⟩

/-- The ordered factor occurrences in the actual private evaluator. -/
theorem bornWith_occurrences (copies capFine stride : ℕ) (box : List Factor) :
    (bornWith N edges ports v copies capFine stride box).directory.occurrences =
      (List.range copies).flatMap (fun i => box.map (fun f => (⟨f,i*stride,i⟩ : Occurrence))) := by
  simp only [Directory.occurrences,Site.directory,bornWith,Site.rows,List.reverse_singleton,List.flatten_cons,
    List.flatten_nil,List.append_nil,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.getD_eq_getElem?_getD,List.getElem?_cons_zero,Option.getD_some,Nat.zero_add]
  have discard {T : Type} (xs ys : List T) (h : ys = []) : xs++ys = xs := by simp [h]
  apply discard
  apply List.flatMap_eq_nil_iff.mpr
  intro r hr
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
  rfl

/-- This site's public pass condition consists precisely of its incidence ties. -/
theorem bornWith_rows_valid (copies capFine stride : ℕ) (box : List Factor) (bank : ℕ → Bool) :
    let s := bornWith N edges ports v copies capFine stride box
    (∀ r ∈ s.rows, r.Valid s.boxes bank) ↔ ∀ r ∈ ties N edges ports v copies capFine stride,
      r.Valid [box] bank := by
  simp only [bornWith,Site.rows,List.reverse_singleton,List.flatten_cons,List.flatten_nil,List.append_nil,
    List.singleton_append,List.forall_mem_cons,Record.Valid,List.length_cons,List.length_nil]
  simp

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0226 (mapM_present)

/-- The private program succeeds exactly when its physical public records and all
original factors at their actual copy offsets succeed. -/
theorem bornWith_accepts (copies capFine stride : ℕ) (box : List Factor) (bank : ℕ → Bool) :
    ((bornWith N edges ports v copies capFine stride box).observe bank).isSome = true ↔
      (∀ r ∈ ties N edges ports v copies capFine stride, r.Valid [box] bank) ∧
      ∀ i < copies, ∀ f ∈ box, (f.observe bank (i*stride) i).isSome = true := by
  let site := bornWith N edges ports v copies capFine stride box
  have pass := bornWith_rows_valid N edges ports v copies capFine stride box bank
  by_cases h : ∀ r ∈ site.rows, r.Valid site.boxes bank
  · rw [Site.observe,ite_eq_left h,Directory.observations,mapM_present,bornWith_occurrences,
      and_iff_right (pass.mp h)]
    simp only [List.mem_flatMap,List.mem_range,List.mem_map,forall_exists_index,and_imp]
    constructor
    · intro hh i hi f hf
      exact hh _ i hi f hf rfl
    · rintro hh _ i hi f hf rfl
      exact hh i hi f hf
  · rw [Site.observe,ite_eq_right h]
    simp only [Option.isSome_none,Bool.false_eq_true,false_iff,not_and]
    intro ht
    exact (h (pass.mpr ht)).elim

/-- A factor's whole data dependence is on relative lanes below the copy stride. -/
def FactorWithin (n : ℕ) : Factor → Prop
  | .truth ws _ | .sign ws _ | .gadget ws _ => ∀ k ∈ ws, k < n
  | .unary _ _ => False

private theorem word_agrees (x y : ℕ → Bool) (off : ℕ) (ws : List ℕ)
    (h : ∀ k ∈ ws, x (off+k) = y (off+k)) :
    word x (ws.map (off+·)) = word y (ws.map (off+·)) := by
  induction ws with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨hk,hks⟩ := List.forall_mem_cons.mp h
    simp [word,hk,ih hks]

/-- Two banks agreeing on the copy produce exactly the same observation, including
gadget identity and sign. -/
theorem factor_agrees (n : ℕ) (f : Factor) (hf : FactorWithin n f) (x y : ℕ → Bool) (off copy : ℕ)
    (h : ∀ k < n, x (off+k) = y (off+k)) : f.observe x off copy = f.observe y off copy := by
  cases f with
  | truth ws _ | sign ws _ | gadget ws _ =>
    simp only [Factor.observe,word_agrees x y off ws (fun k hk => h k (hf k hk))]
  | unary => exact hf.elim

end Packing.BottomRepeat

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTableBoundGrid

/-! # Uniform table bounds for the actual initial routed grid site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse

/-- Bound every stored factor in every actual one-copy site table. -/
def Site.TableBound (s : Site) (M : ℕ) : Prop := ∀ fs ∈ s.boxes, ∀ f ∈ fs, f.TableBound M

/-- Larger table bounds cover the same factor, without changing any of its rows or keys. -/
theorem factor_mono {f : Factor} {M T : ℕ} (h : f.TableBound M) (le : M ≤ T) : f.TableBound T := by
  cases f <;> simp only [Factor.TableBound] at * <;> first | trivial | exact ⟨h.1.trans le,h.2.trans le⟩

/-- Staging a site's old inputs adds only equality records and retains its one-copy tables. -/
theorem Site.TableBound.retain {s : Site} {M : ℕ} (h : s.TableBound M) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).TableBound M := h

end Packing.Inherited

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

private theorem compare_bound (a b : ℕ) : (compareUse a b).TableBound 8 := by simp [compareUse,Factor.TableBound]
private theorem zero_bound (a : ℕ) : (GridPadding.zeroFactor a).TableBound 8 := by simp [GridPadding.zeroFactor,Factor.TableBound]

private theorem stage_bound (rows : List Factor) (n : ℕ) (h : ∀ f ∈ rows, f.TableBound 8) :
    ∀ f ∈ stage n rows, f.TableBound 8 := by
  induction rows generalizing n with
  | nil => simp [stage]
  | cons f fs ih =>
    obtain ⟨hf,ht⟩ := List.forall_mem_cons.mp h
    cases f <;> simp only [stage,List.forall_mem_cons]
    all_goals exact ⟨by first | exact hf | apply compare_bound,ih _ ht⟩

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

/-- Every factor in the actual repeated bottom-site box has at most eight rows and
key entries. This includes the source gates, both staged inputs of each weighted
unary, every padded incidence word and every unused report word. -/
theorem born_tableBound (copies capFine capReport : ℕ) (degree : ∀ u, Fintype.card (CellBox.Lane N u) ≤ 3) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport).TableBound 8 := by
  change ∀ fs ∈ [stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport], ∀ f ∈ fs, Factor.TableBound f 8
  rw [List.forall_mem_singleton]
  simp only [stored,wiring,List.forall_mem_append]
  refine ⟨⟨stage_bound _ _ ?_,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩
  · intro f hf
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
    cases rule : rules u with
    | truth table =>
      simp only [ruleFactor,Factor.TableBound,boolRows,List.length_ofFn]
      exact ⟨(degree u.val).trans (by decide),Nat.pow_le_pow_right (by decide) (degree u.val)⟩
    | unary => trivial
  · intro f hf
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
    exact compare_bound _ _
  · intro f hf
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    exact zero_bound _
  · intro f hf
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    exact zero_bound _
  · intro f hf
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    exact zero_bound _

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankPublicNodes

/-!
# The public part of each sparse site directory

A public entry names each stored one-copy box. Its factors and sweeps are
delivered privately. The public serializer counts the row fields, wiring
guards, and box names throughout the same stable sorting and sewing history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep CellSparse InheritedBank
open scoped Classical

/-- Words and guards of the public records and one public name per opaque box. -/
def Site.publicNodes (s : Site) : ℕ :=
  (Packet.fieldList Packet.record s.rows).length + Directory.recordNodes s.rows + s.boxes.length

/-- Every serialized public row word is included in the public bound. -/
theorem Site.packetRows_le_publicNodes (s : Site) :
    (Packet.fieldList Packet.record s.rows).length ≤ s.publicNodes := by unfold publicNodes; omega

/-- The bound on the full stored program also bounds its public fields. -/
theorem Site.publicNodes_le_staticNodes (s : Site) : s.publicNodes ≤ s.staticNodes := by
  unfold publicNodes staticNodes Directory.tableNodes
  omega

/-- Adding intervals costs only their public equalities and guards. The old
opaque table contents and one-copy sweeps are carried separately. -/
theorem Site.publicNodes_retain (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).publicNodes = s.publicNodes + 1034*cuts.length := by
  have h := s.staticNodes_retain n cuts
  simp only [Site.staticNodes,s.retain_blocks,show (s.retain n cuts).boxes = s.boxes from rfl] at h
  unfold publicNodes
  rw [show (s.retain n cuts).boxes = s.boxes from rfl]
  omega

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

private noncomputable abbrev L := (output e p bin perm positive first q).layout

variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- A physical sorting and sewing stage propagates the public count even when
the immutable private arrays at retained sites are much larger than the
input public allowance. A new template site has a fixed birth charge. -/
theorem roundSites_public_charged (prior : p.layout.Site → ℕ)
    (hin : ∀ v, (old v).incoming = incoming p.layout v)
    (hold : ∀ v, (old v).publicNodes ≤ prior v)
    (hlen : ∀ v, (cuts v).length = tieRows (L e p bin perm positive first q)
      (gathered e p bin perm positive first q (.inl v)) (.inl v))
    (v : (L e p bin perm positive first q).Site) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts v).publicNodes ≤
      nextPrior e p bin perm positive first q prior v := by
  change SiteShape e p S at v
  rcases v with v | v
  · dsimp only [roundSites,nextPrior,Sum.elim_inl]
    rw [Site.publicNodes_retain,hlen]
    exact Nat.add_le_add (hold v) (Nat.mul_le_mul_right _ (by decide : 1034 ≤ 1100))
  · have hs := roundSites_charged e p bin perm positive first q binName position siteID edgeID portID old cuts
      (fun u => (old u).staticNodes) (fun u => (old u).expandedLoad) hin (fun _ => ⟨le_rfl,le_rfl⟩) hlen (.inr v)
    exact (Site.publicNodes_le_staticNodes _).trans hs.1

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGroupedEpochs

/-! # Feeding the grouped public bottom grid to the physical epochs

The topology and cable width of this grid are the ones used by the public
slot placement. Each interval port serves all bottom copies. The potential
bound charges the copies in their actual widths while leaving their literal
and exterior bit assignments available individually through the grouping.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs

open Crossing Shortening Cover Epoch GridPlacement DeckGrid TeamScales
open scoped Classical

variable {D q d p : ℕ} {P A : Type} (width : A → ℕ)
variable (position : (Fin q → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (input : P ≃ Fin p) (order : Fin (Fintype.card (Fin q → Deck (d+2))) ≃ (Fin q → Deck (d+2)))
variable {r n : ℕ} (fit : p ≤ r*n) (s b : ℕ) (owner : A → (Fin q → Deck (d+2)))

/-- The precise grouped bottom topology of Proposition 7.2. -/
noncomputable abbrev groupedGrid := (publicGridSlots position (step q (d+2)) input order (fun _ => 1)
  (r*n) fit s (q*(1+3*d^3))).groupedRepeat width owner b

/-- The same site and channel identifiers still describe the grid after the
private computation is repeated and its live external bits are grouped. -/
def groupedShape : GridShape (groupedGrid width position input order fit s b owner) q (d+1) where
  vertex := Equiv.refl _
  channel := Equiv.refl _
  source _ := rfl
  target _ := rfl

variable {K : Type*} [Field K] (F : Factory D K) (ord : Cube D ≃ Fin q)

/-- The true routed bottom state, including the grouped free ports and its
actual local field tables, in the representation used by the outer history. -/
noncomputable def groupedBottom (table : (groupedGrid width position input order fit s b owner).Tables K) :
    F.State (fun a => b*width a) (d+1) 0 :=
  ⟨⟨_,table⟩,(groupedShape width position input order fit s b owner).routes ord F table⟩

set_option maxHeartbeats 1500000 in
/-- The real initial cost per copy is within the cubic-logarithmic routing
budget, uniformly in the topology of the private box factors. -/
theorem grouped_initial_cost_with_factor {τ C : ℝ} (hC : 1 ≤ C) (hn : 1 ≤ n) (hr : 1 ≤ r) (hb : 0 < b) (hτ : 0 ≤ τ)
    (hsite : (CoverScale.sites (Cube D) (d+1) : ℝ) ≤ r*(n : ℝ)^(9/10 : ℝ))
    (hs : (s : ℝ) ≤ C * volume τ r n) (table : (groupedGrid width position input order fit s b owner).Tables K) :
    (groupedBottom width position input order fit s b owner F ord table).route.potential F.weight / b ≤
      ((1+2*F.weight) * Fintype.card (Direction q) * (96*(4*q+1)+1)) *
        (C * volume τ r n) * (logWidth r n : ℝ)^3 := by
  let G := Fin q → Deck (d+2)
  let _ : Nonempty (Fin q) := ord.symm.nonempty
  let V := CoverScale.sites (Cube D) (d+1)
  let H := cableWidth G (endpointBudget (r*n) s (Fintype.card G)) (q*(1+3*d^3))
  let J := Fintype.card (Direction q)
  let S := groupedShape width position input order fit s b owner
  have vq : CoverScale.sites (Fin q) (d+1) = V := by
    rw [← card_eq_sites (Fin q) (d+1) (inferInstance : Fintype G)]
    exact (Fintype.card_congr (GridShape.coordinate (d := d+1) ord)).trans (card_eq_sites (Cube D) (d+1) _)
  have hp := S.potential_le ord F table (W := b*H) (fun _ => le_rfl)
  have hv : (CoverScale.sites (Fin q) (d+1) : ℝ) ≤ r*(n : ℝ)^(9/10 : ℝ) := by rw [vq]; exact hsite
  have hh := grid_width_budget_with_factor (q := q) (Fin q) hC hn hr hτ hv hs
  have hh' : (V : ℝ)*H ≤ (96*(4*q+1)+1 : ℝ)*(C * volume τ r n)*(logWidth r n : ℝ)^3 := by
    rw [← vq]
    simpa only [H,G,CoverScale.sites,cableWidth,← Nat.card_eq_fintype_card] using hh
  apply (div_le_iff₀ (by exact_mod_cast hb : 0 < (b : ℝ))).mpr
  apply hp.trans
  rw [Nat.cast_mul]
  have hw : 0 ≤ 1+2*F.weight := by linarith [F.weight_pos]
  have hz := mul_le_mul_of_nonneg_left hh' (mul_nonneg (mul_nonneg hw (Nat.cast_nonneg J)) (Nat.cast_nonneg b))
  change (1+2*F.weight) * V * J * (b*H) ≤ ((1+2*F.weight) * J * _) * _ * _ * b
  linarith only [hz]


/-- The per-copy routing cost when the private site budget fits one volume. -/
theorem grouped_initial_cost {τ : ℝ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hb : 0 < b) (hτ : 0 ≤ τ)
    (hsite : (CoverScale.sites (Cube D) (d+1) : ℝ) ≤ r*(n : ℝ)^(9/10 : ℝ))
    (hs : (s : ℝ) ≤ volume τ r n) (table : (groupedGrid width position input order fit s b owner).Tables K) :
    (groupedBottom width position input order fit s b owner F ord table).route.potential F.weight / b ≤
      ((1+2*F.weight) * Fintype.card (Direction q) * (96*(4*q+1)+1)) *
        volume τ r n * (logWidth r n : ℝ)^3 := by
  simpa only [one_mul] using
    (grouped_initial_cost_with_factor width position input order fit s b owner F ord
      (C := 1) le_rfl hn hr hb hτ hsite (by simpa only [one_mul] using hs) table)

section Final

open Filter

/-- On the cover chosen from the actual batch and processor length, run all
epochs on the grouped public grid. Uniformly over all valid histories, the
normalized nonlocal bits are little-o of the exterior allowance. The same
histories sum to the independent bottom tensors on every external assignment. -/
theorem eventually_grouped_histories {τ α : ℝ} (hτ : 0 < τ) (hτ' : τ < 1/2)
    (hgrowth : τ*Real.logb 2 ((CoverScale.factor (Cube D) : ℝ)^F.drop) ≤ α/10)
    (hα : α/10 < 9/10) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
    (r : ℝ) ≤ 2 ^ ((n : ℝ)^ω) →
    let d := CoverScale.initialDepth (Cube D) r n - 1
    ∃ deep : F.floor+1+F.drop*epochs τ n ≤ d+1,
    ∀ {p s b : ℕ} {P A : Type} [Fintype A] (width : A → ℕ)
      (position : (Fin q → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
      (input : P ≃ Fin p) (order : Fin (Fintype.card (Fin q → Deck (d+2))) ≃ (Fin q → Deck (d+2)))
      (fit : p ≤ r*n) (owner : A → Fin q → Deck (d+2))
      (table : (groupedGrid width position input order fit s b owner).Tables K),
      0 < b → (s : ℝ) ≤ volume τ r n →
      let bottom := groupedBottom width position input order fit s b owner F ord table
      let T := epochs τ n
      let H := F.histories deep bottom T
      (∀ x, (F.copies bottom.pack T).tensor x = ∑ j, (H.term j).pack.tensor x) ∧
      ∀ j, (H.term j).route.nonlocalWidth / ((b : ℝ)*F.fan^T) ≤ ε*exterior (τ/5) r n := by
  let C := (1+2*F.weight) * (Fintype.card (Direction q) : ℝ) * (96*(4*(q:ℝ)+1)+1)
  have hw : 0 ≤ 1+2*F.weight := by linarith [F.weight_pos]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨ω,hω,decay⟩ := F.eventually_nonlocal_width hτ hτ' 3
  refine ⟨ω,hω,?_⟩
  intro ε hε
  filter_upwards [eventually_ge_atTop 1,decay C ε hC hε,
    CoverScale.eventually_depths (Cube D) F.drop F.floor hτ.le hgrowth hα] with n hn hd hc
  intro r hr hbatch d
  obtain ⟨hfloor,heq,_,hsite,_⟩ := hc r hr
  have hs : d+1 = CoverScale.initialDepth (Cube D) r n := by
    dsimp only [d,CoverScale.initialDepth]
    omega
  have deep : F.floor+1+F.drop*epochs τ n ≤ d+1 := by rw [hs]; omega
  refine ⟨deep,?_⟩
  intro p s b P A _ width position input order fit owner table hb hsize bottom T H
  have hv : (CoverScale.sites (Cube D) (d+1) : ℝ) ≤ r*(n : ℝ)^(9/10 : ℝ) := by rw [hs]; exact hsite
  have hstart := grouped_initial_cost width position input order fit s b owner F ord hn hr hb hτ.le hv hsize table
  exact ⟨F.histories_tensor (P := A) (bits := fun a => b*width a) deep bottom.pack bottom rfl T le_rfl,hd r hr hbatch hb deep hv bottom hstart⟩

end Final

end Packing.PhysicalEpochs

end BorderVNP
end Computability
end OAI

end
