module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0271
public import OAI.Computability.BorderVNP.PlaneProof.S0218
public import OAI.Computability.BorderVNP.PlaneProof.S0109
public import OAI.Computability.BorderVNP.PlaneProof.S0019
public import OAI.Computability.BorderVNP.PlaneProof.S0219
public import OAI.Computability.BorderVNP.PlaneProof.S0266
public import OAI.Computability.BorderVNP.PlaneProof.S0260

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicBottomCapacity

/-!
# Bottom grid rows and the actual site moves at the start of an epoch

The repeated public grid keeps one site per product tile and one cable per
directed neighbor per tile. Repetition multiplies the cable width, without
adding any cable identifiers. For every nonlocal cable its public direction
gives an explicit allowed integral move with the recorded endpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing Packing DeckGrid GridPlacement
open scoped Classical

variable {q D z leaves copies s hops : ℕ} {P : Type} {bits : P → ℕ}

/-- The actual directed-neighbor public rectangle. -/
def gridShape (tiles directions : ℕ) : Shape := ⟨tiles,tiles*directions⟩

/-- The repeated bottom bundle has a fixed number of public rows per tile. -/
theorem grid_volume {tiles : ℕ} (ht : 1 ≤ tiles) (directions : ℕ) :
    (gridShape tiles directions).volume tiles ≤ (directions+3)*tiles := by
  simp only [gridShape,Shape.volume]
  nlinarith

variable (position : (Fin q → Deck (z+1)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (input : P ≃ Fin leaves) (order : Fin (Fintype.card (Fin q → Deck (z+1))) ≃ (Fin q → Deck (z+1)))

/-- The public grid used for the repeated polynomial batch, with its literal
neighbor channels and per-channel binary widths. -/
noncomputable abbrev grid :=
  (GridPlacement.publicGrid position (DeckGrid.step q (z+1)) input order bits s hops).repeatGrid copies

/-- The physical bottom rows are identified by the given tile order, followed
by the public direction number within each tile. -/
noncomputable def gridRows : Rows (gridShape (Fintype.card (Fin q → Deck (z+1))) (Fintype.card (Direction q)))
    (grid position input order (bits := bits) (s := s) (hops := hops) (copies := copies)) where
  site := order.symm.toEmbedding
  edge := ((Equiv.prodCongr order.symm (Fintype.equivFin (Direction q))).trans finProdFinEquiv).toEmbedding

/-- The actual batch compiler uses the same stable rows for all copy counts. -/
noncomputable def batchGridRows {D q depth m r : ℕ} (copies : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    Rows (gridShape (Fintype.card (Fin q → Deck (depth+2))) (Fintype.card (Direction q)))
      ((DeckGrid.batchGrid q depth m r order position).repeatGrid copies) :=
  gridRows position finProdFinEquiv order

variable {I : Type} [Fintype I] (enum : Fin q ≃ I)

/-- The integral lift of a public directed neighbor, in the physical factor ordering. -/
noncomputable def liftDirection (a : Direction q) : I → gamma 1 :=
  fun i => if enum.symm i = a.1 then ⟨a.2.val,routingGenerators_mem _ a.2.property⟩ else 1

omit [Fintype I] in
/-- Each integral letter reduces to its actual deck-grid channel. -/
theorem liftDirection_reduce (a : Direction q) (d : ℕ) (i : I) :
    (liftDirection enum a i : Deck d) = DeckGrid.step q d a (enum.symm i) := by
  by_cases h : enum.symm i = a.1 <;> simp [liftDirection,DeckGrid.step,productStep,h]

/-- All nonlocal public neighbor channels have genuine allowed integral moves.
The tile at their terminal endpoint is obtained by right multiplication. -/
noncomputable def gridRoutes {R : Type*} (table :
    (grid position input order (bits := bits) (s := s) (hops := hops) (copies := copies)).Tables R)
    {L : ℝ} (allows : ∀ a : I → gamma 1, a ≠ 1 → (∀ i, a i = 1 ∨ (a i).val ∈ routingGenerators) →
      a ∈ allowedMoves I L) : SiteRoutes (Pack.mk _ table) I z L := by
  let M := grid position input order (bits := bits) (s := s) (hops := hops) (copies := copies)
  let origin (v : M.Site) (i : I) := (v (enum.symm i)).out
  let active (e : M.Edge) := decide (DeckGrid.step q (z+1) e.2 ≠ 1)
  have lift (e : M.Edge) (ha : active e = true) : liftDirection enum e.2 ∈ allowedMoves I L := by
    apply allows
    · intro he
      have dne : DeckGrid.step q (z+1) e.2 ≠ 1 := of_decide_eq_true ha
      apply dne
      funext i
      have hi := liftDirection_reduce enum e.2 (z+1) (enum i)
      simpa [he] using hi.symm
    · intro i
      by_cases h : enum.symm i=e.2.1 <;> simp [liftDirection,h,e.2.2.property]
  refine ⟨origin,active,fun e he => ⟨_,lift e he⟩,?_⟩
  intro e he
  funext i
  change (↑(((e.1 * DeckGrid.step q (z+1) e.2) (enum.symm i)).out) : Deck (z+1)) =
    ↑((e.1 (enum.symm i)).out) * ↑(liftDirection enum e.2 i)
  rw [QuotientGroup.out_eq',QuotientGroup.out_eq',liftDirection_reduce]
  rfl

include enum in
/-- One catalog budget supplies these grid routes at every depth and for
arbitrary public widths and private site tables. -/
theorem exists_grid_budget (h : ℝ) : ∃ L > 0, ∀ {R : Type*}
    (table : (grid position input order (bits := bits) (s := s) (hops := hops) (copies := copies)).Tables R),
    ∃ r : SiteRoutes (Pack.mk _ table) I z L, ∀ c, r.active c = decide (DeckGrid.step q (z+1) c.2 ≠ 1) := by
  obtain ⟨L,hL,hgen,_⟩ := exists_move_budget (I := I) h
  exact ⟨L,hL,fun t => ⟨gridRoutes position input order enum t hgen,fun _ => rfl⟩⟩

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryDenseReady

/-! # Reading the complete saved cable directory at a normalized physical node

The physical table carries both the segment fields and a separate presence
column. Dense saving preserves the sparse public queries at their exact row
numbers, including the queries for zero-width occupied cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Packing Shortening Epoch Catalog StaticRows PublicRelative PublicSegments
open scoped Classical BorderVNP.Epoch.Cube

variable {D lev V E w : ℕ} {K : Type*} {P Data : Type} {bits : P → ℕ}

/-- The public site and cable addresses and the site reserved for each virtual row. -/
structure Directory (p : PlacedPack D P bits K (Cube D) lev) (V E : ℕ) where
  /-- Injective site names in the prepared rectangle. -/
  sites : p.pack.layout.Site ↪ Fin V
  /-- Injective cable names in the prepared rectangle. -/
  cables : p.pack.layout.Edge ↪ Fin E
  /-- Site used by the dummy loop at each vacant cable slot. -/
  dummy : Fin E → p.pack.layout.Site

namespace Directory

variable {p : PlacedPack D P bits K (Cube D) lev} (a : Directory p V E)
    (S : Finset (HyperbolicHost (Cube D)))
    (field : PublicSegments.FieldBit (↥S) (Cube D) (lev+1) → Data)

/-- The charged geometry and the independently readable presence column of a stored pack. -/
structure Reads (x : Fin E ⊕ Raw Data V E w w → Bool) : Prop where
  /-- Catalog membership, exact site payload, pointers, widths and charge for the next classifier. -/
  geometry : SegmentReady S p.pack.layout a.sites a.cables a.dummy p.site field p.charged (x ∘ Sum.inr)
  /-- Presence is read independently of charge and width. -/
  present : ∀ j, x (.inl j) = true ↔ j ∈ Set.range a.cables

/-- The same physical rows after saving the pack in dense cable order. -/
noncomputable def dense : Directory (p.dense a.cables) V E :=
  ⟨a.sites,PublicEndpoints.densePublicRows p.pack.layout a.cables,a.dummy⟩

/-- Saving the cable order preserves every actual site name. -/
theorem dense_sites : a.dense.sites = a.sites := rfl

/-- The densely saved cable retains precisely its original stable sparse row. -/
theorem dense_cable (z : p.pack.layout.Edge) :
    a.dense.cables (Names.denseSlot p.pack.layout a.cables z) = a.cables z :=
  PublicEndpoints.densePublicRows_slot p.pack.layout a.cables z

/-- On every assignment the ready table continues to describe the densely stored successor. -/
theorem reads_dense {x : Fin E ⊕ Raw Data V E w w → Bool} (h : a.Reads S field x) :
    a.dense.Reads S field x := by
  refine ⟨PublicParallel.dense_ready h.geometry,?_⟩
  intro j
  exact (h.present j).trans (by
    change j ∈ Set.range a.cables ↔ j ∈ Set.range (PublicEndpoints.densePublicRows p.pack.layout a.cables)
    rw [PublicEndpoints.densePublicRows_range])

end Directory

private noncomputable def sewnRows {D m nEdges nSeeds : ℕ} [NeZero D] {K : Type*} [Field K]
    {P A : Type} [Fintype A] {bits : P → ℕ} (e : PaidIdentity K D m) (N : Pack D P bits K)
    (label : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (orient : N.layout.Edge → Bool)
    (hist : CombiningStep.Counts e N label perm) (old : N.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds) :
    (CombiningStep.output e N label perm orient (0,false) hist).layout.Edge ↪ Fin (edgeCapacity e nEdges nSeeds) :=
  outputRows e N label perm orient (0,false) hist old seed

namespace Stage

variable {m copies d d' nSeeds nSites : ℕ} [NeZero D] [Field K] {B : Type} [Fintype B]
    {child : Fin copies → PlacedPack D P bits K (Cube D) d} (s : Stage m B d' child)
    (e : PaidIdentity K D m)

set_option maxHeartbeats 1600000 in
/-- Exact saved directory at a histogram of the densely sorted physical stage.
Its cable rows are the actual old-band, hook, residual and bank candidates of
the successor serializer. -/
noncomputable def directory (old : (raw child).layout.Site ↪ Fin nSites)
    (seed : ((Cube D → Deck (d'+1)) × B) ↪ Fin nSeeds)
    (dummy : Fin (edgeCapacity e s.rowCount nSeeds) →
      SiteShape e s.input ((Cube D → Deck (d'+1)) × B))
    (hist : s.Index e) :
    Directory (s.result e hist) (siteCapacity e nSites nSeeds) (edgeCapacity e s.rowCount nSeeds) :=
  by
    let N := s.input
    let out := CombiningStep.output e N s.label s.perm s.orient (0,false) hist
    let cols : N.layout.Edge ↪ Fin s.rowCount := CutCircuit.denseRows (raw child).layout s.slot
    refine ⟨?_,?_,?_⟩
    · change SiteShape e N _ ↪ Fin _
      exact siteRows e N old seed
    · change out.layout.Edge ↪ Fin _
      exact sewnRows e N s.label s.perm s.orient hist cols seed
    · exact dummy

/-- The old vertices and new bank sites are stored at exactly the row numbers
computed by the public site directory. These names are unaffected by the
subsequent dense cable save. -/
theorem directory_sites (old : (raw child).layout.Site ↪ Fin nSites)
    (seed : ((Cube D → Deck (d'+1)) × B) ↪ Fin nSeeds)
    (dummy : Fin (edgeCapacity e s.rowCount nSeeds) → SiteShape e s.input ((Cube D → Deck (d'+1)) × B))
    (hist : s.Index e) : (s.directory e old seed dummy hist).sites = siteRows e s.input old seed := rfl

/-- Stable numeric cable row, with the actual sorted old cable, cut band,
or seed-template cable used by the native serializer. -/
noncomputable def cableNumber (seed : ((Cube D → Deck (d'+1)) × B) ↪ Fin nSeeds)
    (hist : s.Index e) (z : (s.result e hist).pack.layout.Edge) : ℕ :=
  (outputRows e s.input s.label s.perm s.orient (0,false) hist
    (CutCircuit.denseRows (raw child).layout s.slot) seed z).val

/-- The actual saved directory uses the serializer's numeric cable rows. -/
theorem directory_cableNumber (old : (raw child).layout.Site ↪ Fin nSites)
    (seed : ((Cube D → Deck (d'+1)) × B) ↪ Fin nSeeds)
    (dummy : Fin (edgeCapacity e s.rowCount nSeeds) → SiteShape e s.input ((Cube D → Deck (d'+1)) × B))
    (hist : s.Index e) (z : (s.result e hist).pack.layout.Edge) :
    ((s.directory e old seed dummy hist).cables z).val = s.cableNumber e seed hist z := rfl

end Stage
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenTotalPayload

/-! # Total scalar payload from the measured local record counts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped BigOperators Classical

variable {D : ℕ} {P T : Type*} [Fintype P] [Fintype T] {bits : P → ℕ}
    {N : Network D P bits}

/-- Each box's scalar payload is charged by the expanded records in its
actual host tile. The sum over the physical sites is at most the number of
tiles times the measured per-tile record ceiling. -/
theorem payload_sum_le_tiles (prior payload : N.Site → ℕ) (address : N.Site → T) (cap : ℕ)
    (measured : ∀ t, localRecords N true prior payload (fun v => address v = t) ≤ cap) :
    ∑ v, payload v ≤ Fintype.card T * cap := by
  classical
  have tile (t : T) : (∑ v : {v : N.Site // address v = t}, payload v.val) ≤ cap := by
    have boxes : testedWidth payload (fun v => address v = t) ≤
        testedWidth (fun v => boxCost true (prior v) (payload v)) (fun v => address v = t) := by
      unfold testedWidth
      apply Finset.sum_le_sum
      intro v _
      split
      · simp [boxCost, recordCost]
        omega
      · simp
    have loc := measured t
    unfold localRecords at loc
    have ht : testedWidth payload (fun v => address v = t) ≤ cap := by omega
    unfold testedWidth at ht
    rw [←Finset.sum_filter] at ht
    have eq := Finset.sum_subtype (F := inferInstance) (p := fun v : N.Site => address v = t)
      (Finset.univ.filter (fun v => address v = t)) (fun v => by simp) payload
    exact eq ▸ ht
  rw [←Fintype.sum_fiberwise address payload]
  calc
    _ ≤ ∑ _ : T, cap := Finset.sum_le_sum fun t _ => tile t
    _ = _ := by simp

end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicRoundInput

/-!
# Shared physical input of the cut directory and the moved site table

The circuit reconstructs the geometric cable labels from the preceding raw
site table. The same per-copy selection drives the numeric cable bins and the
site-placement wires. Only the input occupancy flags are carried separately,
so zero-width live edges remain distinguishable from reserved holes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRoundInput

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Hecke Packing PackMotions PreparedBins
open PublicSegments PublicPopulation PublicRelative Framed PublicDirectory
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Raw pack input, with its saved occupation flags and selected motion bank. -/
abbrev Inputs (Data M : Type*) (q l copies V E w : ℕ) :=
  (Fin E ⊕ Raw Data V E w w) ⊕ Motion M q l copies

variable {Data M T : Type*} [Fintype Data] [Fintype M] [Fintype T] {q l copies V E w : ℕ}

private noncomputable def cableInput (g : Frame (Raw Data V E w w) (Classified Data T V E w w)) :
    Frame (Inputs Data M q l copies V E w) (Source Data T M q l copies V E w) :=
  let old := Frame.initial (Sum.inl ∘ Sum.inr)
  parallelFrame (Frame.initial Sum.inl) (parallelFrame (Frame.initial Sum.inr) (g.subst old))

private theorem cableInput_eval (g : Frame (Raw Data V E w w) (Classified Data T V E w w))
    (occ : Fin E → Bool) (raw : Raw Data V E w w → Bool) (motion : Motion M q l copies → Bool) :
    (cableInput g).eval (Sum.elim (Sum.elim occ raw) motion) = Sum.elim (Sum.elim occ raw) (Sum.elim motion (g.eval raw)) := by
  have read : (Frame.initial (Sum.inl ∘ Sum.inr : Raw Data V E w w → Inputs Data M q l copies V E w)).eval
      (Sum.elim (Sum.elim occ raw) motion) = raw := funext fun _ => by simp
  funext j
  rcases j with j | (j | j) <;> simp [cableInput,Frame.subst_eval,read]

variable {D n m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
variable {Candidates : Type} [Fintype Candidates] [DecidableEq Candidates]
variable (index : Candidates ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)

/-- Read the two site-table operands directly from a shared classified source.
The numeric directory, the candidate bank, and the site mover can all consume
the same set of geometric labels. -/
private def sharedSitePin : PreInput M Data q l copies V E w w → Source Data T M q l copies V E w :=
  Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inr)

set_option maxHeartbeats 1800000 in
/-- Assemble the numeric cut inputs and site-mover inputs for any already
reconstructed set of geometric labels. In particular, the selector can reuse
the very same labels that were used to score all candidate motions. -/
theorem ready_from_classified_frames :
    ∃ C c : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (Data : Type*) [Fintype Data] (V E w copies seeds : ℕ)
      (home : Fin E → Fin copies) (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data)
      (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin seeds),
      let pat := sitePattern (n := n) B
      let Src := Source Data (↥B.types) Candidates q (d+2*n) copies V E w
      let pins := jointPins (V := V) (k := w) (w := w) B enum home field (M := Candidates)
      let r := Nat.clog 2 (Fintype.card B.Bin)
      let k := r+keyWidth q (d+2*n)
      let code := Framed.seedCode (fun t : B.types => t.val.radius) B.chart n
      ∃ f : Frame Src (Table Src E k ⊕ BatchPorts q pat S d copies V seeds),
        f.size ≤ (1+E*(C*(d+1)^c)+E*r*(2*Fintype.card B.Bin+1)+1) +
          seeds*(pat.bins+90*q*(d+2*n+1)) ∧
        ∀ {P : Type} {bits : P → ℕ} (input : Fin copies → Pack D P bits K)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (active : ∀ i, (input i).layout.Edge → Bool) (L : Labels B input active sites)
          (oldSite : (parallelPacks input).layout.Site ↪ Fin V) (slot : (parallelPacks input).layout.Edge ↪ Fin E)
          (dummy : Fin E → (parallelPacks input).layout.Site) (occ : Fin E → Bool) (raw : Raw Data V E w w → Bool)
          (y : Classified Data (↥B.types) V E w w → Bool),
          (∀ z, home (slot z) = z.1) → (∀ i, occ i = true ↔ i ∈ Set.range slot) →
          PublicEndpoints.Represents (parallelPacks input).layout oldSite slot dummy (raw ∘ Sum.inr) →
          PhysicalReads B enum (by omega) field input active sites L slot y →
          ∀ (pick : Fin copies → Candidates) (shift : Fin copies → Cube D → Deck (d+2*n)) (sizeBound : ℕ),
            (∑ z, (parallelPacks input).layout.width z) ≤ sizeBound →
            Nat.clog 2 (DirectoryCircuit.widthMultiplier e*sizeBound+1) ≤ w →
            let motion := motionWires enum pick shift
            let run := f.eval (Sum.elim (Sum.elim occ raw) (Sum.elim motion y))
            let bin := jointTags B (fun j => (index j).1) (fun j => (index j).2) input active sites L pick shift
            DirectoryCircuit.Ready e (populationPins (Sum.inr ∘ pins.live) oldField)
              (columns occupied oldField) (addressCode enum (binCode B.Bin)) seed (parallelPacks input)
              bin (fun _ => true) oldSite slot (nextDummy e (parallelPacks input) slot dummy seed) (run ∘ Sum.inl) ∧
            run ∘ Sum.inr = preFields enum pat (candidateIndex B index) field seed code Prod.fst (Sum.elim motion raw) := by
  obtain ⟨C,c,make⟩ := preCable_frames e B enum (fun j => (index j).1) (fun j => (index j).2)
  refine ⟨C,c,?_⟩
  intro d hd Data inst V E w copies seeds home field seed pat Src pins r k code
  obtain ⟨num,ns,_,nr⟩ := make d hd w copies V E home field
  obtain ⟨geo,gs,geoRead⟩ := preBatchPorts_frames enum pat d copies V E w w (candidateIndex B index) field seed code Prod.fst
  let tap : Frame Src (PreInput Candidates Data q (d+2*pat.depth) copies V E w w) := Frame.initial sharedSitePin
  let out := parallelFrame num (geo.subst tap)
  refine ⟨out,?_,?_⟩
  · have size := (Frame.subst_size geo tap).trans (Nat.zero_add geo.size)
    exact (parallelFrame_size num (geo.subst tap)).le.trans (Nat.add_le_add ns (size.le.trans gs))
  · intro P bits input sites active L oldSite slot dummy occ raw y owner present names read pick shift bound total room motion run bin
    let x : Src → Bool := Sum.elim (Sum.elim occ raw) (Sum.elim motion y)
    have left : run ∘ Sum.inl = num.eval x := funext fun j => parallelFrame_eval_inl _ _ _ j
    have ports : tap.eval x = Sum.elim motion raw := by
      funext j
      exact (Frame.initial_eval sharedSitePin x j).trans (by cases j <;> rfl)
    refine ⟨left.symm ▸ nr input active sites L oldSite slot dummy seed pick shift owner occ raw y present
      names read bound total room,?_⟩
    funext j
    exact (parallelFrame_eval_inr num (geo.subst tap) x j).trans ((Frame.subst_eval geo tap x j).trans
      ((congrFun (congrArg geo.eval ports) j).trans (congrFun (geoRead _) j)))

set_option maxHeartbeats 1800000 in
/-- A single producer for `DirectoryCircuit.checked_fields` and
`PublicRelative.chargedGeometry_frames_of_reads`. The labels shared between the
cable and site outputs are recovered before any whole-pack motion is chosen. -/
theorem ready_frames :
    ∃ cut A a C c : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d), cut ≤ d+2*n+2*n →
    ∀ (Data : Type*) [Fintype Data] (V E w copies seeds : ℕ), V ≤ 2^w →
      ∀ (home : Fin E → Fin copies) (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data)
        (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin seeds),
      let pat := sitePattern (n := n) B
      let Src := Source Data (↥B.types) Candidates q (d+2*n) copies V E w
      let pins := jointPins (V := V) (k := w) (w := w) B enum home field (M := Candidates)
      let r := Nat.clog 2 (Fintype.card B.Bin)
      let k := r+keyWidth q (d+2*n)
      let code := Framed.seedCode (fun t : B.types => t.val.radius) B.chart n
      ∃ f : Frame (Inputs Data Candidates q (d+2*n) copies V E w)
        (Table Src E k ⊕ BatchPorts q pat S d copies V seeds),
        f.size ≤ (300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+Fintype.card Data+1)^3 +
          (1+E*(A*(d+2*n+2*n+1)^a+2*Fintype.card B.types+3))) +
          (1+E*(C*(d+1)^c)+E*r*(2*Fintype.card B.Bin+1)+1) +
          seeds*(pat.bins+90*q*(d+2*n+1)) ∧
        ∀ {P : Type} {bits : P → ℕ} (input : Fin copies → Pack D P bits K)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (valid : ∀ i v, relativeAt _ (by omega) (sites i v) ∈ S)
          (charged : ∀ i, (input i).layout.Edge → Bool)
          (oldSite : (parallelPacks input).layout.Site ↪ Fin V) (slot : (parallelPacks input).layout.Edge ↪ Fin E)
          (dummy : Fin E → (parallelPacks input).layout.Site) (occ : Fin E → Bool) (raw : Raw Data V E w w → Bool),
          (∀ z, home (slot z) = z.1) → (∀ i, occ i = true ↔ i ∈ Set.range slot) →
          PublicEndpoints.Represents (parallelPacks input).layout oldSite slot dummy (raw ∘ Sum.inr) →
          (∀ (v : (parallelPacks input).layout.Site) j, raw (.inr (.inl (oldSite v,field j))) =
            siteAtBits (by omega) (sites v.1 v.2) (valid _ _) j) →
          (∀ z : (parallelPacks input).layout.Edge, raw (.inl (slot z)) = charged z.1 z.2) →
          (∀ i z, charged i z = true → dist (sites i ((input i).layout.src z)) (sites i ((input i).layout.dst z)) ≤ 2*h) →
          let active := positiveMask input sites charged
          ∃ L : Labels B input active sites, ∀ (pick : Fin copies → Candidates)
            (shift : Fin copies → Cube D → Deck (d+2*n)) (sizeBound : ℕ),
            (∑ z, (parallelPacks input).layout.width z) ≤ sizeBound →
            Nat.clog 2 (DirectoryCircuit.widthMultiplier e*sizeBound+1) ≤ w →
            let motion := motionWires enum pick shift
            let run := f.eval (Sum.elim (Sum.elim occ raw) motion)
            let bin := jointTags B (fun j => (index j).1) (fun j => (index j).2) input active sites L pick shift
            DirectoryCircuit.Ready e (populationPins (Sum.inr ∘ pins.live) oldField)
              (columns occupied oldField) (addressCode enum (binCode B.Bin)) seed (parallelPacks input)
              bin (fun _ => true) oldSite slot (nextDummy e (parallelPacks input) slot dummy seed) (run ∘ Sum.inl) ∧
            run ∘ Sum.inr = preFields enum pat (candidateIndex B index) field seed code Prod.fst (Sum.elim motion raw) := by
  obtain ⟨cut,A,a,reader⟩ := reconstruct_frames B enum
  obtain ⟨C,c,make⟩ := ready_from_classified_frames e B enum index
  refine ⟨cut,A,a,C,c,?_⟩
  intro d hd hcut Data inst V E w copies seeds fit home field seed pat Src pins r k code
  obtain ⟨g,gs,gr⟩ := reader _ (by omega) hcut Data V E w w fit field
  obtain ⟨both,bs,ready⟩ := make d hd Data V E w copies seeds home field seed
  let out := both.subst (cableInput g)
  refine ⟨out,?_,?_⟩
  · rw [show out = both.subst (cableInput g) from rfl,Frame.subst_size]
    simp only [cableInput,parallelFrame_size,Frame.subst_size,Frame.initial_size,zero_add]
    simpa only [Nat.add_assoc] using Nat.add_le_add gs bs
  · intro P bits input sites valid charged oldSite slot dummy occ raw owner present names payload mask short active
    obtain ⟨L,read⟩ := gr input sites valid charged oldSite slot dummy raw names payload mask short
    refine ⟨L,?_⟩
    intro pick shift bound total room motion run bin
    have ok := ready input sites active L oldSite slot dummy occ raw (g.eval raw) owner present names read
      pick shift bound total room
    have eq : run = both.eval (Sum.elim (Sum.elim occ raw) (Sum.elim motion (g.eval raw))) := by
      funext j
      simp [run,out,Frame.subst_eval,cableInput_eval]
    exact eq.symm ▸ ok

end Shortening.PublicRoundInput

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicPackFrontWires

/-!
# Shared data wires for the physical pack selector

The original occupied directory, merged endpoint table and classified rows
are saved at their production gates. Motion decoding consumes the same
classification outputs and each component is built once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open PublicSegments PublicParallel Cover Cover.AddressCircuit Epoch PreparedBins Crossing Packing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

variable {X S R Y Z : Type*} [Fintype X] [Fintype S] [Fintype R] [Fintype Y] [Fintype Z]

/-- Combine a saved/raw source, its classification, and the motion decoded
from that classification. The saved and classified outputs are direct taps. -/
noncomputable def frontWires (merge : Frame X (S ⊕ R)) (classify : Frame R Y) (motion : Frame Y Z) :
    Frame X ((S ⊕ R) ⊕ (Z ⊕ Y)) :=
  let read := (classify.subst (Frame.initial Sum.inr)).withInput
  let move := (motion.subst (Frame.initial Sum.inr)).withInput
  let pins : (S ⊕ R) ⊕ (Z ⊕ Y) → ((S ⊕ R) ⊕ Y) ⊕ Z :=
    Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))
  ((move.select pins).subst read).subst merge

/-- The front-end gate list contains exactly one copy of each stage. -/
theorem frontWires_size (merge : Frame X (S ⊕ R)) (classify : Frame R Y) (motion : Frame Y Z) :
    (frontWires merge classify motion).size = merge.size + (classify.size+motion.size) := by
  simp [frontWires]

/-- Saving rows and the independent occupied bits preserves every merged
field and feeds the literal classification to the literal motion selector. -/
theorem frontWires_eval (merge : Frame X (S ⊕ R)) (classify : Frame R Y) (motion : Frame Y Z)
    (x : X → Bool) :
    let saved := merge.eval x
    let y := classify.eval (saved ∘ Sum.inr)
    (frontWires merge classify motion).eval x = Sum.elim saved (Sum.elim (motion.eval y) y) := by
  intro saved y
  let classRead := (classify.subst (Frame.initial (Sum.inr : R → S ⊕ R))).withInput
  have hread : (Frame.initial (Sum.inr : R → S ⊕ R)).eval saved = saved ∘ Sum.inr := funext fun _ => by simp
  have cls : classRead.eval saved = Sum.elim saved y := by
    funext v
    cases v <;> simp [classRead,y,hread]
  let moved := (motion.subst (Frame.initial (Sum.inr : Y → (S ⊕ R) ⊕ Y))).withInput
  have hin : (Frame.initial (Sum.inr : Y → (S ⊕ R) ⊕ Y)).eval (Sum.elim saved y) = y := funext fun _ => by simp
  have mo : moved.eval (Sum.elim saved y) = Sum.elim (Sum.elim saved y) (motion.eval y) := by
    funext v
    cases v <;> simp [moved,hin]
  funext v
  simp only [frontWires,Frame.subst_eval,Frame.select_eval]
  change moved.eval (classRead.eval saved)
    ((Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))) v) = _
  rw [cls,mo]
  rcases v with v | (v|v) <;> rfl

variable {D n d k : ℕ} {Port : Type} {bits : Port → ℕ} {K : Type*}

private theorem cast_ne {I : Type} {a b : ℕ} (h : a=b) (x y : SurfaceHost I a) :
    levelCast h x ≠ levelCast h y ↔ x ≠ y := by cases h; rfl

/-- Classifying the positive part after reindexing the depth selects exactly
the positive-length charged cables of the physical child. -/
theorem positiveMask_childSites (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n)) :
    positiveMask (fun i => (child i).pack) (childSites child) (fun i => (child i).charged) =
      fun i => (child i).active := by
  funext i a
  simp only [positiveMask,childSites,PlacedPack.active,cast_ne]

/-- Ownership of each occupied row is read from the corresponding physical
rectangle of the merged directory. -/
theorem parallelName_owner {k E : ℕ} {Edge : Fin k → Type*} (rows : ∀ i, Edge i ↪ Fin E)
    (a : Σ i, Edge i) : (finProdFinEquiv.symm (parallelName rows a)).1 = a.1 := by
  exact congrArg Prod.fst (unflat_flat a.1 (rows a.1 a.2))

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end
