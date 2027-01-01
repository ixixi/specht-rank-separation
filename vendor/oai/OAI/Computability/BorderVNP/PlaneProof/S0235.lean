module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0227
public import OAI.Computability.BorderVNP.PlaneProof.S0228
public import OAI.Computability.BorderVNP.PlaneProof.S0223
public import OAI.Computability.BorderVNP.PlaneProof.S0186
public import OAI.Computability.BorderVNP.PlaneProof.S0157
public import OAI.Computability.BorderVNP.PlaneProof.S0176
public import OAI.Computability.BorderVNP.PlaneProof.S0215
public import OAI.Computability.BorderVNP.PlaneProof.S0188
public import OAI.Computability.BorderVNP.PlaneProof.S0224
public import OAI.Computability.BorderVNP.PlaneProof.S0209
public import OAI.Computability.BorderVNP.PlaneProof.S0201
public import OAI.Computability.BorderVNP.PlaneProof.S0206
public import OAI.Computability.BorderVNP.PlaneProof.S0117
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0220
public import OAI.Computability.BorderVNP.PlaneProof.S0175
public import OAI.Computability.BorderVNP.PlaneProof.S0195
public import OAI.Computability.BorderVNP.PlaneProof.S0173

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicRelativeJoined

/-!
# Physical meaning of the sparse endpoint join on the successor table

The emitted geometry fields name the actual sewn quotient sites. Consequently
the single sparse join retrieves a canonical pair for each occupied cable and
two copies of the reserved site for each hole. The charge bit remains a
separate input, since the two endpoint lookups do not depend on it.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Epoch Catalog Crossing CombiningStep Cover Cover.AddressCircuit StaticRows PublicEndpoints
open PublicEndpoints.Successor PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D lev V E w : ℕ} {P : Type*} {bits : P → ℕ} {B : Type*} [Fintype B]

/-- Correspondence to the sparse type reader's exact site payload, padded
cable directory and occupancy bit on every stable row. -/
structure GeometryTable (S : Finset (HyperbolicHost (Cube D))) (N : Network D P bits)
    (sites : N.Site ↪ Fin V) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)
    (pos : N.Site → SurfaceHost (Cube D) (lev+1)) (field : FieldBit (↥S) (Cube D) (lev+1) → B)
    (y : Next B V E w → Bool) : Prop where
  /-- Every quotient site is in the fixed successor catalog. -/
  valid : ∀ v, relative lev (pos v) ∈ S
  /-- Addresses and widths of all rows, occupied and padded. -/
  names : PublicEndpoints.Represents N sites rows dummy (y ∘ Sum.inl)
  /-- Cable row occupancy is independent of its width or charge. -/
  occupied : ∀ r, y (.inr r) = true ↔ r ∈ Set.range rows
  /-- Actual site fields in the next-stage reader's wire order. -/
  payload : ∀ v j, y (.inl (.inl (sites v,field j))) = siteBits (pos v) (valid v) j

/-- Physical occupied and padded endpoint pairs read by the sparse join.
The same joined payload works for any choice of downstream charge wires. -/
theorem GeometryTable.join_rows {S : Finset (HyperbolicHost (Cube D))} {N : Network D P bits}
    {sites : N.Site ↪ Fin V} {rows : N.Edge ↪ Fin E} {dummy : Fin E → N.Site}
    {pos : N.Site → SurfaceHost (Cube D) (lev+1)} {field : FieldBit (↥S) (Cube D) (lev+1) → B}
    {y : Next B V E w → Bool} (g : GeometryTable S N sites rows dummy pos field y)
    (charge : Fin E → Bool) (fit : V ≤ 2^w) :
    let input : Raw B V E w w → Bool := Sum.elim charge (y ∘ Sum.inl)
    let output := (expand B w fit).eval input
    (∀ e, output ∘ pairAt field (rows e) =
      endpointBits (pos (N.src e)) (pos (N.dst e)) (g.valid _) (g.valid _)) ∧
    ∀ i, i ∉ Set.range rows → let v := dummy (Packing.Names.rowSlot i)
      output ∘ pairAt field i = endpointBits (pos v) (pos v) (g.valid v) (g.valid v) := by
  intro input out
  exact ⟨expanded_occupied N sites rows dummy pos g.valid field input fit g.names g.payload,
    expanded_unused N sites rows dummy pos g.valid field input fit g.names g.payload⟩

variable {q m : ℕ} [NeZero D] {K : Type*} [Field K] {A : Type} [Fintype A]
variable (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

/-- The source circuit and serializer give exactly the representation consumed
by the sparse geometric join in the next round, for every histogram branch. -/
theorem placement_geometry_of_reads (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) {d copies sites edges seeds w : ℕ}
    (home : Fin sites → Fin copies) {sf : Frame (BatchPorts q pat S d copies sites seeds)
      (Fin (siteCapacity e sites seeds) × (ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)))}
    (batch : BatchRows enum pat e S d home sf) (lev : ℕ) (hl : lev+1=d+2*pat.depth)
    (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
    (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites)
    (rows : N.layout.Edge ↪ Fin edges) (seed : A ≃ Fin seeds)
    (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
    (geo : BatchPorts q pat S d copies sites seeds → Bool)
    (reads : PlacementReads N bin perm enum pat S home g a old seed.toEmbedding geo)
    (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (counts : Counts e N bin perm)
    (c : CableFields e A edges w → Bool)
    (y : Next (ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)) (siteCapacity e sites seeds)
      (edgeCapacity e edges seeds) w → Bool)
    (result : Result e N bin perm positive old rows seed dummy first counts
      (Sum.elim (sf.eval geo) c) y) :
    GeometryTable (pat.nextSites e S) (output e N bin perm positive first counts).layout
      (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first counts rows seed.toEmbedding)
      dummy (g.postSites N bin perm e positive counts) (segmentField enum (pat.nextSites e S) hl) y := by
  have valid := actual_sites e N bin perm positive lev pat S g counts a.copyMotion a.oldLift a.oldDeck
    a.oldType a.moved a.code a.chartEq a.deck a.projects
  refine ⟨valid,result.rows,result.occupied,?_⟩
  intro v j
  let field := segmentField enum (pat.nextSites e S) hl
  have h := batch.placement_rows_of_reads N bin perm enum pat e S home lev hl g a old seed.toEmbedding geo reads
    positive counts v (field j)
  exact (result.sites (_,field j)).trans (h.trans (congrFun
    (quotientRow_siteBits enum (pat.nextSites e S) hl _ (valid v)) j))

/-- The source circuit and serializer give exactly the representation consumed
by the sparse geometric join in the next round, for every histogram branch. -/
theorem placement_geometry (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) {d copies sites edges seeds w : ℕ}
    (home : Fin sites → Fin copies) {sf : Frame (BatchPorts q pat S d copies sites seeds)
      (Fin (siteCapacity e sites seeds) × (ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)))}
    (batch : BatchRows enum pat e S d home sf) (lev : ℕ) (hl : lev+1=d+2*pat.depth)
    (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
    (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites)
    (rows : N.layout.Edge ↪ Fin edges) (seed : A ≃ Fin seeds)
    (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
    (pick : Fin copies → Fin pat.moves) (shift : Fin copies → Cube D → gamma 1)
    (hp : ∀ v, pick (home (old v)) = a.copyMotion v) (hs : ∀ v, shift (home (old v)) = a.oldDeck v)
    (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (counts : Counts e N bin perm)
    (c : CableFields e A edges w → Bool)
    (y : Next (ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)) (siteCapacity e sites seeds)
      (edgeCapacity e edges seeds) w → Bool)
    (result : Result e N bin perm positive old rows seed dummy first counts
      (Sum.elim (sf.eval (placementInput N bin perm enum pat S d lev g a old seed.toEmbedding pick shift)) c) y) :
    GeometryTable (pat.nextSites e S) (output e N bin perm positive first counts).layout
      (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first counts rows seed.toEmbedding)
      dummy (g.postSites N bin perm e positive counts) (segmentField enum (pat.nextSites e S) hl) y := by
  exact placement_geometry_of_reads N bin perm enum pat e S home batch lev hl g a old rows seed dummy _
    (placementInput_reads N bin perm enum pat S d lev g a old seed.toEmbedding pick shift home hp hs)
    positive first counts c y result

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancy

/-! # Physical occupancy alongside the successor segment table

A live interval can have width zero and a retained cable can have its charge cleared.
The old-cable directory therefore needs the successor serializer's separate occupancy bit.
The same charge computation supplies both this directory and the geometric classifier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing StaticRows CombiningStep VPVNP.VerifierNetwork

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] (B : Type*) [Fintype B]
variable (nSites nEdges w : ℕ) {nSeeds : ℕ} (seed : A ≃ Fin nSeeds)
variable (f : Frame (Source e B A nSites nEdges nSeeds w)
  (Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w))

/-- The geometric segment table together with one independent presence bit per public cable. -/
noncomputable def occupiedSegmentInput : Frame (Source e B A nSites nEdges nSeeds w)
    (Fin (edgeCapacity e nEdges nSeeds) ⊕
      PublicSegments.Raw B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w w) :=
  (withCharges e B nSites nEdges w seed f).select
    (Sum.elim (Sum.inl ∘ Sum.inr) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl)))

/-- Keeping the occupancy wires uses the same gates as producing the segment table alone. -/
theorem occupiedSegmentInput_size :
    (occupiedSegmentInput e B nSites nEdges w seed f).size =
      (segmentInput e B nSites nEdges w seed f).size := by
  simp only [occupiedSegmentInput,segmentInput,Frame.select_size]

variable (x : Source e B A nSites nEdges nSeeds w → Bool)

/-- Dropping the presence wires recovers the existing next-epoch reader on every input. -/
theorem occupiedSegmentInput_raw :
    (occupiedSegmentInput e B nSites nEdges w seed f).eval x ∘ Sum.inr =
      (segmentInput e B nSites nEdges w seed f).eval x := by
  funext j
  simp only [Function.comp_apply,occupiedSegmentInput,segmentInput,Frame.select_eval,Sum.elim_inr]

/-- The presence wire is the exact output of the successor serializer. -/
theorem occupiedSegmentInput_flag (i : Fin (edgeCapacity e nEdges nSeeds)) :
    (occupiedSegmentInput e B nSites nEdges w seed f).eval x (.inl i) = f.eval x (.inr i) :=
  (Frame.select_eval ..).trans (withCharges_table e B nSites nEdges w seed f x (.inr i))

variable [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (oldSite : p.layout.Site ↪ Fin nSites)
variable (old : p.layout.Edge ↪ Fin nEdges)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
variable (first : Fin D × Bool) (q : Counts e p bin perm)

/-- Presence is equivalent to having a cable in the actual sewn layout, for all widths. -/
theorem occupiedSegmentInput_occupied
    (out : Result e p bin perm positive oldSite old seed dummy first q x (f.eval x))
    (i : Fin (edgeCapacity e nEdges nSeeds)) :
    (occupiedSegmentInput e B nSites nEdges w seed f).eval x (.inl i) = true ↔
      i ∈ Set.range (outputRows e p bin perm positive first q old seed.toEmbedding) := by
  rw [occupiedSegmentInput_flag]
  exact out.occupied i

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionPacketWords

/-! # Actual packed word banks in the native gathered reference packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA

variable {w d : ℕ}

private theorem word_window {w : ℕ} (mem : Memory w) (base : ℕ)
    (before after : List Bool) (xs : List (List Bool))
    (bits : ∀ j < (before ++ xs.flatten ++ after).length, (mem (base+j)).val =
      ((before ++ xs.flatten ++ after)[j]?.getD false).toNat) :
    DiagonalTallyBits.WordsAt mem (base+before.length) xs := by
  apply DiagonalResidueRAM.wordsAt_of_flat
  intro j
  have hj := j.isLt
  have mid : before.length+j.val < (before ++ xs.flatten).length := by
    simp only [List.length_append]
    omega
  have lt : before.length+j.val < (before ++ xs.flatten ++ after).length := by
    simp only [List.length_append] at mid ⊢
    omega
  have h := bits _ lt
  rw [List.getElem?_append_left mid, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hj, Option.getD_some, ← Nat.add_assoc] at h
  exact h

/-- The contiguous literal packet supplies the exact two decoded word banks and
the trailing reference index, all at their native addresses. -/
theorem ReferencePacket.word_banks (packet : ReferencePacket w d) (mem : Memory w) (dense : ℕ)
    (bitAt : ∀ i < packet.bits.length, (mem (dense+i)).val = (packet.bits[i]?.getD false).toNat) :
    DiagonalTallyBits.WordsAt mem dense (packet.entry.map wordBits) ∧
      DiagonalTallyBits.WordsAt mem (dense+packet.entry.length*w) ((List.ofFn packet.extension).map wordBits) ∧
      ∀ i : Fin d, (mem (dense+packet.offset+i.val)).val = (packet.reference i).toNat := by
  let front := (packet.entry.map wordBits).flatten
  let extension := (List.ofFn packet.extension).map wordBits
  have hfront : front.length = packet.entry.length*w := by
    change (packet.entry.flatMap wordBits).length = _
    simp [List.length_flatMap]
  have split : packet.bits = front ++ extension.flatten ++ List.ofFn packet.reference := by
    simp [ReferencePacket.bits,front,extension,List.flatMap_def]
  constructor
  · have h := word_window mem dense [] (extension.flatten ++ List.ofFn packet.reference) (packet.entry.map wordBits)
    apply (Nat.add_zero dense) ▸ h
    change ∀ i < ([] ++ front ++ (extension.flatten ++ List.ofFn packet.reference)).length, _
    simpa only [List.nil_append,List.append_assoc,split] using bitAt
  constructor
  · rw [← hfront]
    apply word_window mem dense front (List.ofFn packet.reference) extension
    simpa only [split] using bitAt
  · intro i
    have hi : packet.offset+i.val < packet.bits.length := by rw [packet.bits_length]; omega
    have h := bitAt _ hi
    simpa only [packet.reference_at i,Option.getD_some,Nat.add_assoc] using h

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalStretchAssembly

/-! # The final scale and quantifier inference of the border stretch theorem

The remaining program obligation has two concrete outputs on the same wired
signed machine. They are the exact polynomial expansion and the native live
column. The arithmetic branch independently rules out that pair of outputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP Filter
open scoped Classical BigOperators

/-- Public physical sizes chosen for the stretch proof before the later field
and matrix pin. A team count is positive by construction. -/
structure StretchSchedule where
  /-- Exponent in the candidate gate count. -/
  σ : ℝ
  /-- Exponent in the number of processors per team. -/
  ρ : ℝ
  positive : 0 < σ
  separated : σ < ρ
  /-- One less than the number of teams. -/
  teamsPred : ℕ → ℕ
  /-- Bits on each direct exterior link per processor. -/
  link : ℕ → ℕ
  /-- Binary width of each table-entry occurrence count. -/
  multBits : ℕ → ℕ
  /-- Width of the transmitted global subtotals. -/
  tally : ℕ → ℕ
  /-- Word width of the physical RAM. -/
  word : ℕ → ℕ
  /-- Interior wire names of a single team of processors. -/
  Edge : ℕ → Type
  [finiteEdge : ∀ n, Fintype (Edge n)]
  resources : ∃ W e : ℕ, ∀ᶠ n : ℕ in atTop,
    teamsPred n + 1 + multBits n + tally n + word n ≤ W*(adviceScale σ ρ n+1)^e

attribute [instance] StretchSchedule.finiteEdge

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

/-- Native target for a fixed shortening and cube. For every sufficiently
large length, the actual packed layout, local programs and transmitted data
must produce a finite signed-path certificate. The chart and entry circuit
have a shared, length-independent polynomial resource estimate. -/
def NativeColumns (q : ℕ) (G : PaidIdentity K D m) (aux : ι → K) (S : StretchSchedule) : Prop :=
  ∀ f : ℕ → ℕ, PolynomiallyBounded f → ∀ A C : ℕ, ∀ᶠ n : ℕ in atTop,
    let r := stretch S.ρ n
    let s := stretch S.σ n
    let T := f (adviceScale S.σ S.ρ n)
    ∀ k, k+1 = n → ∀ (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
      (R : CommonField G aux q k s ord) (chart : AdvisedBranch R),
      letI : Fact R.p.Prime := ⟨R.prime⟩
      letI : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
      ReaderInputs chart (S.teamsPred n+1) r (S.multBits n) T →
      S.tally n ≤ T → S.word n ≤ T →
      ∀ reader : ChosenReader chart (S.teamsPred n+1) r (S.multBits n) (S.tally n) (S.word n) (T+6),
        reader.charge ≤ A*(T+1)^C →
        ∃ t inner, Nonempty (reader.Realization t (S.link n) inner (S.Edge n))

/-- Once the native construction supplies its physical column, the same
`σ` works for all fields of the given characteristic. -/
theorem stretch_of_native_columns (q : ℕ) [CharP K q] (G : PaidIdentity K D m)
    (aux : ι → K) (S : StretchSchedule) (run : NativeColumns q G aux S)
    (F : Type*) [Field F] [CharP F q] :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^S.σ) ≤ borderSize n (map (Int.castRingHom F) (Pstar n)) := by
  obtain ⟨W,e,hphysical⟩ := S.resources
  let physical n := S.teamsPred n+1+S.multBits n+S.tally n+S.word n
  obtain ⟨f,hf,_,supply⟩ := eventually_reader_inputs q G aux S.positive S.separated physical hphysical
  obtain ⟨A,C,chooseReader⟩ := exists_chosen_reader G aux
  apply stretch_bound_of_exclusion
  filter_upwards [supply,run f hf A C,eventually_ge_atTop 1] with n provide execute hn
  intro small
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)) := (Fintype.equivFin _).trans
    (finCongr (by simp [Nat.mul_comm]))
  let n := k+1
  let r := stretch S.ρ n
  let s := stretch S.σ n
  let T := f (adviceScale S.σ S.ρ n)
  obtain ⟨room,charts⟩ := provide
  have ht : S.tally n ≤ T := (show S.tally n ≤ physical n by dsimp [physical]; omega).trans room
  have hw : S.word n ≤ T := (show S.word n ≤ physical n by dsimp [physical]; omega).trans room
  obtain ⟨R,chart,inputs⟩ := charts k rfl s le_rfl (S.teamsPred n+1) (by dsimp [physical,n]; omega)
    (S.multBits n) (by dsimp [physical,n]; omega) ord F small
  let : Fact R.p.Prime := ⟨R.prime⟩
  let : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
  obtain ⟨reader,cost,excluded⟩ := chooseReader chart (S.teamsPred n) r (S.multBits n)
    (S.tally n) (S.word n) T (S.link n) (S.Edge n) inputs ht hw
  obtain ⟨t,inner,col⟩ := execute k rfl ord R chart inputs ht hw reader cost
  exact (excluded t inner).false col.some

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.GeometryAdviceFrame

/-! # Physical evaluation of every output of the Section 6 geometry frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryFrameEncoding

variable {σ : Type*} [Fintype σ] {w u o b : ℕ}

set_option maxRecDepth 4000 in
/-- Starting with the advised bits installed on the actual processor tapes, the fixed
native program accepts exactly the valid assignments of the original shared Boolean
frame. The accepting trace is unique. Every output word is the value of the original
MSB-first wires and the complete runtime obeys the charged serialization bound. -/
theorem frame_execute (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : BroadcastFrame) (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (frame : VerifierNetwork.Frame σ (Outputs o b)) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool)
    (x : Fin u → Bool) (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val) :
    let t := compile frame pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub m f a L P l base start src t x →
      ((∃ es bits, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,s⟩ m bits = some es) ↔
        frame.eval input (.inr ()) = true) ∧
      (frame.eval input (.inr ()) = true →
        ∃ es z mz, Runs pub mac reconstruct s m es z mz ∧
          traceCost es ≤ GeometryAdviceRate.ticks t.size u o b w ∧
          (∀ i : Fin o, mz (l.dest+i) = word w (ParseBatchSort.value fun j => frame.eval input (.inl (i,j)))) ∧
          (∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
            fs = es ∧ bits = es.map TeamRAM.Event.choices)) := by
  intro t input layout h
  have eq : GeometryOutput.validBit t (Sum.elim x Fin.elim0) = frame.eval input (.inr ()) :=
    GeometryOutput.compiled_valid frame pins _
  have valid (hv : frame.eval input (.inr ()) = true) :=
    reconstruct_runs pub mac s m f a L P l base start src t x fit space layout h (eq.trans hv)
  constructor
  · constructor
    · rintro ⟨es,bits,accepted⟩
      by_contra bad
      obtain ⟨⟨z,mz,r⟩,_⟩ := (Code.execute_iff_runs (by decide : reconstruct.withoutAccept = true)).mp accepted
      exact reconstruct_invalid pub mac s m f a L P l base start src t x fit space layout h
        (eq.trans (Bool.eq_false_iff.mpr bad)) r
    · intro hv
      obtain ⟨es,z,mz,r,_,_,_⟩ := valid hv
      exact ⟨es,_,r.execute⟩
  · intro hv
    obtain ⟨es,z,mz,r,charge,choice,out⟩ := valid hv
    refine ⟨es,z,mz,r,?_,?_,?_⟩
    · simpa only [cost,GeometryOutput.stagedTicks,GeometryOutput.packetCount,
        GeometryAdviceRate.ticks,GeometryAdviceRate.packetWords,Nat.add_assoc] using charge
    · intro i
      rw [out.words i]
      exact congrArg (word w) (congrArg ParseBatchSort.value (funext fun j => bit_eval frame pins i j _))
    · intro bits fs
      rw [Code.execute_iff_runs (by decide : reconstruct.withoutAccept = true)]
      constructor
      · rintro ⟨⟨_,_,other⟩,order⟩
        obtain ⟨rfl,_,_⟩ := unique_returns (c := reconstruct) (by decide) r other
          (tail := fs.flatMap TeamRAM.Event.choices) (tail' := []) (by rw [choice]; simp)
        exact ⟨rfl,order.symm⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨⟨z,mz,r⟩,rfl⟩

end GeometryAdvice

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketDelivered

/-! # Original-site bits in the cell initializer's physical RAM

A native local copy or checked remote transmission is the last writer of a designated
consumer slot. Protecting the literal source against earlier writes connects that
consumer to the prepared processor inputs. The transmitted strings are the actual
one-copy factor encodings, including the private length headers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Source

open VPVNP.BurstRAM
open BorderVNP.RoutingISA
open BorderVNP.RoutingISA.Transmission
open BorderVNP.Packing.Directory (Layout Row)

/-- A concrete scheduled transfer, with a protected literal source and a last writer
at the destination. A remote transfer also checks the two real relay endpoints. -/
inductive Receipt {w : ℕ} : TeamHistory w → TeamHistory w → ℕ → ℕ → Prop
  | localCopy (h : TeamHistory w) (i j dst : ℕ)
      (write : LastWrite h.rows h.team h.count i .dataHere j dst)
      (room : (h.rows i).source.val + j < 2^w)
      (protect : ∀ k ≤ i, (h.rows k).protectsCell h.team ((h.rows i).source.val+j)) :
      Receipt h h ((h.rows i).source.val+j) dst
  | relay (sender receiver : TeamHistory w) (i j dst : ℕ)
      (row : i < sender.count) (offset : j < (sender.rows i).width.val)
      (sending : (sender.rows i).selected sender.team = some (some .sendData))
      (received : LastWrite receiver.rows receiver.team receiver.count i .receiveB j dst)
      (wire : sender.before i ((sender.rows i).senderAddress sender.pub (sender.before i) j) =
        receiver.linkWord i .receiveB 9 j)
      (protect : ∀ k < i, (sender.rows k).protectsCell sender.team ((sender.rows i).source.val+j)) :
      Receipt sender receiver ((sender.rows i).source.val+j) dst

/-- The checked slot contains exactly the original source word for either delivery role. -/
theorem Receipt.read {w : ℕ} {sender receiver : TeamHistory w} {src dst : ℕ}
    (receipt : Receipt sender receiver src dst) : receiver.history.val.2.2 dst = sender.initial src := by
  cases receipt
  case localCopy =>
    rename_i i j room protect write
    rw [sender.local_data write,Fin.val_add,Fin.val_ofNat,
      Nat.mod_eq_of_lt (write.slot_lt.trans (sender.rows i).width.isLt),Nat.mod_eq_of_lt room]
    unfold bitMemory
    rw [rangeMemory_eq_of_outside]
    · apply tableMemory_protected
      exact fun k hk => protect k hk.le
    · intro d hd
      have fit := (protect i le_rfl .dataHere write.selected d hd).1
      have := write.slot_lt
      omega
    · intro d hd
      have out := (protect i le_rfl .dataHere write.selected d hd).2
      have := write.slot_lt
      omega
  case relay =>
    rename_i i j row offset sending protect wire received
    rw [sender.remote_data receiver row offset sending received wire]
    exact tableMemory_protected sender.rows sender.team sender.pub sender.initial sender.bits i _ protect

/-- Readback of every original site from the actual team histories. The directory uses
the common padded description width. Each original bit has its own physical source
row and arrives at the slot of its cell, including when a site straddles two tails. -/
theorem delivered_strings {w : ℕ} (hw : 0 < w) (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (literalHead : ℕ → ℕ → ℕ → Bool) (strings : Fin d.entries → Fin d.description → Bool)
    (hp : 0 < d.processors) (ht : 0 < d.literal/2) (short : d.description ≤ d.literal/2)
    (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    (L : ℕ → Pins.Layout) (P : ∀ t, Pins.ProcessorFields (L t))
    (hlit : ∀ t, d.literal = (L t).literal) (hproc : ∀ t, d.processors = (L t).processors)
    (guess : ℕ → ℕ → Bool) (mem : ℕ → Memory w) (loaded : ∀ t, (P t).ContainsInput (mem t))
    (scratchI : ∀ t, (L t).processors*(L t).stride ≤ (L t).ibase)
    (scratchH : ∀ t, (L t).processors*(L t).stride ≤ (L t).hbase)
    (literals : ∀ t p, (P t).literal p = List.ofFn (fun i : Fin d.literal =>
      d.literalBit literalHead strings t p.val i.val))
    (history : ℕ → TeamHistory w) (owner cellBase : ℕ → ℕ)
    (initial : ∀ t, (history t).initial = Pins.preparedMemory (L t) (guess t) (mem t) (L t).count)
    (routes : ∀ r ∈ d.directory pp lp, r.team < d.teams → ∀ e < r.width,
      Receipt (history r.team) (history (owner r.cell)) (r.sourceBase (L r.team)+e)
        (cellBase r.cell+r.slot+e)) (j : Fin d.entries) :
    ∀ b : Fin d.description, readings (history (owner (pp j).1)).history.val.2.2
      (cellBase (pp j).1 + (pp j).2 + b.val) = (strings j b).toNat := by
  intro b
  obtain ⟨r,hr,e,he,team,cell,slot,source⟩ := d.private_source_word pp lp literalHead
    strings j b hp ht short fits L P hlit hproc guess mem loaded
    scratchI scratchH literals
  have route := (routes r hr team e he).read
  have right := congrFun (initial r.team) (r.sourceBase (L r.team)+e)
  have eqWord := route.trans (right.trans source)
  rw [cell,Nat.add_assoc,slot,← Nat.add_assoc] at eqWord
  have cap : 1 < 2^w := Nat.one_lt_pow hw.ne' (by decide)
  change ((history _).history.val.2.2 _).val = _
  rw [eqWord,Fin.val_ofNat,Nat.mod_eq_of_lt]
  cases strings j b <;> simp_all

/-- Original factor bytes in the physically received single-box reservation. -/
theorem delivered_sites {w : ℕ} (hw : 0 < w) (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (literalHead : ℕ → ℕ → ℕ → Bool) (width : ℕ) (fs : Fin d.entries → List Factor)
    (hp : 0 < d.processors) (ht : 0 < d.literal/2) (short : d.description ≤ d.literal/2)
    (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    (L : ℕ → Pins.Layout) (P : ∀ t, Pins.ProcessorFields (L t))
    (hlit : ∀ t, d.literal = (L t).literal) (hproc : ∀ t, d.processors = (L t).processors)
    (guess : ℕ → ℕ → Bool) (mem : ℕ → Memory w) (loaded : ∀ t, (P t).ContainsInput (mem t))
    (scratchI : ∀ t, (L t).processors*(L t).stride ≤ (L t).ibase)
    (scratchH : ∀ t, (L t).processors*(L t).stride ≤ (L t).hbase)
    (literals : ∀ t p, (P t).literal p = List.ofFn (fun i : Fin d.literal =>
      d.literalBit literalHead (fun j => siteString width (fs j)) t p.val i.val))
    (history : ℕ → TeamHistory w) (owner cellBase : ℕ → ℕ)
    (initial : ∀ t, (history t).initial = Pins.preparedMemory (L t) (guess t) (mem t) (L t).count)
    (routes : ∀ r ∈ d.directory pp lp, r.team < d.teams → ∀ e < r.width,
      Receipt (history r.team) (history (owner r.cell)) (r.sourceBase (L r.team)+e)
        (cellBase r.cell+r.slot+e)) (j : Fin d.entries) :
    Delivered (description := d.description) (readings (history (owner (pp j).1)).history.val.2.2)
      (cellBase (pp j).1 + (pp j).2) width (fs j) := by
  intro b _
  exact delivered_strings hw d pp lp literalHead (fun j => siteString width (fs j)) hp ht short fits
    L P hlit hproc guess mem loaded scratchI scratchH literals history owner cellBase initial routes j b

end CellSparse.Packet.Source

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeHostScatterProgram

/-! # Running the physical host-cable scatter across the whole compressed directory

The outer scan charges a constant per cable and per owned incident bit. The
complete memory image includes both endpoint visits and all skipped cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Visit the two endpoints of each descriptor in its public order. -/
def traversal : Code := .seq (.copy 13 0) (.whileLt 13 5 rowStep)

/-- Load the shared public frame and scatter all owned host inputs. -/
def program : Code := setup.seq traversal

/-- Upper bound charging the bit loop only on the team's owned crossing endpoints. -/
def traversalTicks (l : Layout) (before : ℕ → ℕ) : ℕ :=
  2+l.count*(rowOverhead+1)+l.incident before*(scatterStep.slots+1)

/-- Numerical clock of the native code: 68 setup and terminating ticks,
82 per cable, and 22 per copied incident bit. -/
theorem program_ticks (l : Layout) (before : ℕ → ℕ) :
    setup.slots + traversalTicks l before = 68 + 82*l.count + 22*l.incident before := by
  rw [traversalTicks,setup_slots,show rowOverhead = 81 by decide,show scatterStep.slots = 21 by decide]
  omega

/-- The outer loop visits the actual compressed table, and the visited prefix
retains the input words needed to execute every later row. -/
theorem run_traversal {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) (s : Bank w) (m : Memory w)
    (ready : l.Ready (.ofWords s m)) (initial : readings m = before) :
    BoundedRun pub macros traversal s m (traversalTicks l before) (fun z =>
      l.Ready z ∧ z.reg 13 = l.count ∧ z.mem = l.prefix before l.count) := by
  let I (i : ℕ) (u : Bank w) (mu : Memory w) := l.Ready (.ofWords u mu) ∧ (u 13).val = i ∧
    readings mu = l.prefix before i ∧ l.Frozen before (readings mu)
  have fields (i : ℕ) (u : Bank w) (mu : Memory w) (h : I i u mu) :
      (u 13).val = i ∧ (u 5).val = l.count := ⟨h.2.1,h.1 5 (by decide)⟩
  have step (i : ℕ) (hi : i < l.count) (u : Bank w) (mu : Memory w) (h : I i u mu) :
      ∃ es t mt, Runs pub macros rowStep u mu es t mt ∧ I (i+1) t mt ∧ traceCost es ≤ rowTicks l before i := by
    obtain ⟨es,t,mt,run,cost,ready',idx,mem⟩ := run_rowStep pub macros l before fit hi u mu h.1 h.2.1 h.2.2.2
    have both := ((h.2.2.2.copyEnd fit hi false).copyEnd fit hi true)
    change readings mt = _ at mem
    refine ⟨es,t,mt,run,⟨ready',idx,?_,mem ▸ both⟩,cost⟩
    simpa only [Layout.prefix,← h.2.2.1] using mem
  have init := (Code.copy 13 0).runFixed pub macros s m trivial
  obtain ⟨es,u,mu,load,loadCost,img⟩ := init
  have initI : I 0 u mu := by
    change l.Ready (.ofWords u mu) ∧ (NatState.ofWords u mu).reg 13 = 0 ∧
      (NatState.ofWords u mu).mem = l.prefix before 0 ∧ l.Frozen before (NatState.ofWords u mu).mem
    rw [img]
    refine ⟨fun r hr => ?_,ready 0 (by decide),initial,?_⟩
    · have ne : r ≠ 13 := by rintro rfl; norm_num at hr
      change Function.update _ 13 _ r = _
      rw [Function.update_of_ne ne]
      exact ready r hr
    · change l.Frozen before (readings m)
      rw [initial]
      exact fun _ _ => rfl
  obtain ⟨fs,t,mt,loop,done,cost⟩ := Transmission.loop_runs 13 5 rowStep l.count (rowTicks l before)
    I fields step 0 (Nat.zero_le _) u mu initI
  have sum : (∑ j ∈ Finset.Ico 0 l.count, (rowTicks l before j + 1)) =
      l.count*(rowOverhead+1) + l.incident before*(scatterStep.slots+1) := by
    rw [Nat.Ico_zero_eq_range]
    simp_rw [rowTicks,show ∀ x, rowOverhead+x+1 = (rowOverhead+1)+x by omega]
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.sum_mul,
      Layout.incident,Nat.cast_id,Nat.mul_add]
  rw [sum] at cost
  refine ⟨es++fs,t,mt,.seq load loop,?_,done.1,done.2.1,done.2.2.1⟩
  change traceCost es ≤ 1 at loadCost
  rw [Transmission.cost_append]
  dsimp only [traversalTicks]
  omega

/-- The fixed native program starts on the real physical frame and produces
the complete host-cable image, with time linear in descriptor and owned bit counts. -/
theorem run_program {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : readings pub 0 = l.frame) (frame : l.Frame (readings m))
    (frameFit : l.frame+94 < 2^w) (headerFit : readings m (l.frame+63)+8 < 2^w) :
    BoundedRun pub macros program s m (setup.slots+traversalTicks l (readings m)) (fun z =>
      l.Ready z ∧ z.reg 13 = l.count ∧ z.mem = l.prefix (readings m) l.count) := by
  apply (run_setup pub macros l s m hf frame frameFit headerFit).seq
  intro u mu hu
  exact run_traversal pub macros l (readings m) fit u mu hu.1 hu.2

/-- Every completed native run on the physical frame has the stated clock and
output image. This uses uniqueness of the trace of the deterministic program. -/
theorem program_all_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : readings pub 0 = l.frame) (frame : l.Frame (readings m))
    (frameFit : l.frame+94 < 2^w) (headerFit : readings m (l.frame+63)+8 < 2^w)
    {es : List (TeamRAM.Event w)} {t : Bank w} {mt : Memory w} (run : Runs pub macros program s m es t mt) :
    traceCost es ≤ setup.slots+traversalTicks l (readings m) ∧ l.Ready (.ofWords t mt) ∧
      (t 13).val = l.count ∧ readings mt = l.prefix (readings m) l.count := by
  obtain ⟨fs,u,mu,ok,cost,done⟩ := run_program pub macros l s m fit hf frame frameFit headerFit
  obtain ⟨rfl,rfl,rfl⟩ := run.unique_of_deterministic (by decide) ok
  exact ⟨cost,done⟩

/-- Starting from just the public frame, the actual word arrays determine the
layout, final image, and numerical clock of the scatter. -/
theorem run_fromFrame {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let before := readings m
    let base := readings pub 0
    let l := Layout.fromFrame base before
    l.Fits w before → base+94 < 2^w → before (base+63)+8 < 2^w →
    BoundedRun pub macros program s m (68+82*l.count+22*l.incident before) (fun z =>
      l.Ready z ∧ z.reg 13 = l.count ∧ z.mem = l.prefix before l.count) := by
  intro before base l fit frameFit headerFit
  rw [← program_ticks]
  exact run_program pub macros l s m fit rfl (Layout.fromFrame_frame ..) frameFit headerFit

/-- Each successful native traversal reads back every owned cable bit at its
actual bank destination and leaves the exterior complement untouched. -/
theorem program_readback {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {es : List (TeamRAM.Event w)} {t : Bank w} {mt : Memory w}
    (run : Runs pub macros program s m es t mt) :
    let before := readings m
    let base := readings pub 0
    let l := Layout.fromFrame base before
    l.Fits w before → base+94 < 2^w → before (base+63)+8 < 2^w → l.SeparateDestinations before →
    traceCost es ≤ 68+82*l.count+22*l.incident before ∧
      (∀ i < l.count, ∀ side, l.Owned before i side → ∀ j < l.width before i,
        readings mt (l.dest before i side+j) = before (l.source before i side j)) ∧
      ∀ a, (∀ i < l.count, ∀ side, l.Owned before i side →
        a < l.dest before i side ∨ l.dest before i side+l.width before i ≤ a) → readings mt a = before a := by
  intro before base l fit frameFit headerFit apart
  obtain ⟨cost,_,_,mem⟩ := program_all_runs pub macros l s m fit rfl (Layout.fromFrame_frame ..) frameFit headerFit run
  rw [mem]
  exact ⟨(program_ticks l before) ▸ cost,l.prefix_readback before apart⟩


end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketInitializer

/-! # A native sparse private-cell packet initializer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM RationalHitting.StackLanguage CellPacketEncode Packing.Directory.ISA

/-- Physical intervals of a single scheduled call together with the source interpretation. -/
structure Task where
  /-- First word of the three-word source descriptor array. -/
  descriptorBase : ℕ
  /-- First word of the external assignment bit array. -/
  externalBase : ℕ
  /-- First word of the Boolean scratch interval. -/
  scratchBase : ℕ
  /-- First packed word of the private call argument. -/
  burstBase : ℕ
  /-- Sparse input ranges in private generator order. -/
  chunks : List Chunk
  /-- External input assignment in physical stack order. -/
  external : List Bool

/-- Encoded sparse directory before the private input envelope is added. -/
def Task.packet (t : Task) : List Bool := t.chunks.flatMap Chunk.bits

/-- Complete argument of the sparse private cell, including its input assignment. -/
def Task.payload (t : Task) : List Bool := envelope t.packet t.external

/-- The exact physical packed argument returned by the writer. -/
def Task.burst (t : Task) (w : ℕ) : List (Word w) := CompactFrame.pack w t.payload

/-- Exact chronological memory effect, with scratch digits and actual burst words. -/
def Task.image {w : ℕ} (t : Task) (m : Memory w) : Memory w :=
  putWords (putWords m t.scratchBase (t.payload.map fun b => DiagonalResidueRAM.word w b.toNat))
    t.burstBase (t.burst w)

/-- Initial values of the packet initializer's nine live controls. -/
structure Task.Registers (t : Task) {w : ℕ} (s : Bank w) : Prop where
  constants : Constants (readings s)
  cursor : readings s 2 = t.descriptorBase
  stop : readings s 3 = t.descriptorBase+3*t.chunks.length
  externalBase : readings s 4 = t.externalBase
  externalLength : readings s 5 = t.external.length
  scratch : readings s 6 = t.scratchBase
  burst : readings s 7 = t.burstBase
  width : readings s 8 = w
  write : readings s 20 = t.scratchBase

/-- Source data in the scheduled team's memory before packet construction. -/
structure Task.Stored (t : Task) {w : ℕ} (m : Memory w) : Prop where
  descriptors : WordsAt (readings m) t.descriptorBase (CellPacket.descriptors t.chunks)
  chunks : ∀ c ∈ t.chunks, c.Stored (readings m)
  external : CompactWrite.Source m t.externalBase t.external

/-- Non-overlap and representability of physical machine addresses. -/
structure Task.Room (t : Task) (w : ℕ) : Prop where
  positive : 0 < w
  chunkEnd : ∀ c ∈ t.chunks, c.endSource ≤ t.scratchBase
  tableEnd : t.descriptorBase+3*t.chunks.length ≤ t.scratchBase
  externalApart : CompactWrite.Disjoint t.externalBase t.external.length t.scratchBase t.payload.length
  burstApart : CompactWrite.Disjoint t.scratchBase t.payload.length t.burstBase (t.burst w).length
  sourceFit : t.externalBase+t.external.length < 2^w
  scratchFit : t.scratchBase+t.payload.length < 2^w
  burstFit : t.burstBase+(t.burst w).length ≤ 2^w
  countFit : (t.burst w).length < 2^w

/-- Public code for a complete private-cell argument, independent of all directory data. -/
def initializer : Code := .seq chunksLoop finish

/-- Bound in source-word encoding, private one-copy descriptions, and transmitted bits. -/
def Task.cost (t : Task) (w : ℕ) : ℕ := chunksCost w t.chunks + finishCost t.packet t.external

/-- Execute the complete initializer against actual word-addressed sources. The returned
base and count are exactly the register arguments of the native private call. -/
theorem initializer_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (t : Task) (s : Bank w) (m : Memory w) (regs : t.Registers s) (src : t.Stored m) (room : t.Room w) :
    BoundedRun pub macros initializer s m (t.cost w) (fun z =>
      z.reg 5 = t.burstBase ∧ z.reg 15 = (t.burst w).length ∧ z.mem = readings (t.image m)) := by
  let pre := pairWord t.packet
  let post := [true] ++ t.external
  have eq : t.payload = pre++post := envelope_eq t.packet t.external
  have plen : t.payload.length = pre.length+post.length := by rw [eq,List.length_append]
  have fit := room.scratchFit
  rw [plen] at fit
  apply (chunks_run (pub := pub) (macros := macros) t.chunks s m t.descriptorBase t.scratchBase
    regs.constants regs.cursor regs.stop regs.write src.descriptors src.chunks room.chunkEnd room.tableEnd
    (by change t.scratchBase+pre.length<2^w; omega)).seq
  rintro s' m' ⟨per,_,cur,mem⟩
  change readings s' 20 = t.scratchBase + pre.length at cur
  change readings m' = putDigits (readings m) t.scratchBase pre at mem
  have prefixSource : CompactWrite.Source m' t.scratchBase pre := by
    intro i hi
    change readings m' (t.scratchBase+i) = _
    rw [mem]
    exact putDigits_read _ _ _ ⟨i,hi⟩
  have sep : t.externalBase + t.external.length ≤ t.scratchBase ∨
      t.scratchBase+t.payload.length ≤ t.externalBase := room.externalApart
  have ext : CompactWrite.Source m' t.externalBase t.external := by
    intro i hi
    change readings m' (t.externalBase+i) = _
    rw [mem,putDigits_outside _ _ _ _ (by omega)]
    exact src.external i hi
  have suffix : CompactWrite.Disjoint t.externalBase t.external.length (t.scratchBase+pre.length) post.length := by
    unfold CompactWrite.Disjoint; omega
  have stage : m' = putWords m t.scratchBase (pre.map fun b => DiagonalResidueRAM.word w b.toNat) :=
    funext fun i => Fin.ext (congrFun (mem.trans (putDigits_eq_putWords m t.scratchBase pre room.positive)) i)
  have run := finish_run (pub := pub) (macros := macros) s' m' t.packet t.external t.externalBase t.scratchBase
    t.burstBase room.positive (per.constants regs.constants) ((per 4 (by decide)).trans regs.externalBase)
    ((per 5 (by decide)).trans regs.externalLength) ((per 6 (by decide)).trans regs.scratch)
    ((per 7 (by decide)).trans regs.burst) ((per 8 (by decide)).trans regs.width) cur prefixSource ext
    suffix room.burstApart room.sourceFit room.scratchFit room.burstFit room.countFit
  apply run.mono le_rfl
  rintro z ⟨base,count,memory⟩
  refine ⟨base,count,?_⟩
  have join : suffixMemory m' (t.scratchBase+pre.length) t.external =
      putWords m t.scratchBase (t.payload.map fun b => DiagonalResidueRAM.word w b.toNat) := by
    rw [eq,List.map_append,putWords_append,List.length_map,←stage]
    rfl
  change z.mem = readings (putWords (suffixMemory m' (t.scratchBase+pre.length) t.external) t.burstBase (t.burst w)) at memory
  rw [join] at memory
  exact memory

/-- The burst read at the actual returned registers obtains exactly the sparse private input. -/
theorem initializer_burst {w : ℕ} {s : Bank w} {m m' : Memory w} (t : Task)
    (base : readings s 5 = t.burstBase) (count : readings s 15 = (t.burst w).length)
    (mem : readings m' = readings (t.image m)) :
    TeamRAM.previous m' (.burst (s 5).val (s 15).val) = t.burst w := by
  have eq : m' = t.image m := funext fun i => Fin.ext (congrFun mem i)
  change TeamRAM.previous m' (.burst (readings s 5) (readings s 15)) = _
  rw [base,count,eq,Task.image,CompactWrite.previous_putWords]

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAStageLink

/-! # Physically staged instructions of the signed matrix evaluator

The literal and epoch-program loaders, raw data lowering, per-packet finite
table lookup, and tally materialization are part of the static word table.
The remaining group instructions specify the label and ownership computations
and the local scatter and cell argument preparation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM

/-- Prepare owners, emit original literal and pin delivery rows, and append the
shared selector and crossing lists computed from the declared group widths. -/
def publicGroups (owners shared : Code) : Code :=
  .block [owners, Transmission.DataWriter.program, shared]

/-- Only the true per-packet table lookup and checked per-cell reported data
supply the occurrence counts passed to the native tally stage. -/
def tallied (requests : Code) : Code :=
  .block [requests, DiagonalTallyPacket.packetLookup, DiagonalTallyMaterialize.materialize]

/-- Native staged evaluator, with its ordinary literal frame installation,
Boolean epoch-frame evaluation, concrete transmission-row writer and residue
query evaluator all included in the assembled instruction table. -/
def staged (owners shared arguments requests : Code) : Code :=
  assemble ExtendedFrame.install GeometryAdvice.reconstruct (publicGroups owners shared)
    arguments (tallied requests)

/-- A native path through the staged table runs through the physical loads,
validations and private calls in exactly the order encoded by the assembler. -/
theorem staged_execute_iff {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {owners shared arguments requests : Code}
    (ho : owners.withoutAccept = true) (hs : shared.withoutAccept = true)
    (ha : arguments.withoutAccept = true) (hr : requests.withoutAccept = true)
    {s : Bank w} {m bits es} :
    let c := staged owners shared arguments requests
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros c s m es t mt) ∧ es.map TeamRAM.Event.choices = bits := by
  have data : Transmission.DataWriter.program.withoutAccept = true := by decide
  have packet : DiagonalTallyPacket.packetLookup.withoutAccept = true := by decide
  have reports : DiagonalTallyMaterialize.materialize.withoutAccept = true := by decide
  exact execute_iff (by decide) (by decide)
    (by simp only [publicGroups,Code.block,Code.withoutAccept,ho,data,hs,Bool.and_self]) ha
    (by simp only [tallied,Code.block,Code.withoutAccept,hr,packet,reports,Bool.and_self])

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellLocalFactor

/-! # Printing a factor from its short local packet

One factor call receives three sweep parameters, the block's starting occurrence, base,
stride, and number of factors, the factor ordinal, and the actual factor table. It has no
pointer to the rest of the cell directory. The fixed local procedure recreates the compact
address expressions under the current loop counter and its weakened version.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram

/-- Fixed scalar arguments to one of the three site-factor passes. -/
abbrev Params := ℕ × ℕ × ℕ

/-- Starting occurrence, wire base, copy stride, and one-copy factor count. -/
abbrev BlockFields := ℕ × ℕ × ℕ × ℕ

/-- Local information supplied once to an actual one-factor call. -/
abbrev Input := (Params × BlockFields) × (ℕ × Factor)

/-- Three binary sweep parameters. -/
abbrev paramsCode := prodCode Nat.bits (prodCode Nat.bits Nat.bits)

/-- Binary scalar fields of a block. -/
abbrev fieldsCode := prodCode Nat.bits (prodCode Nat.bits (prodCode Nat.bits Nat.bits))

/-- The actual tuple encoding on the private procedure's input port. -/
abbrev code := prodCode (prodCode paramsCode fieldsCode) (prodCode Nat.bits Typed.factor)

/-- Signed evaluation, gadget range validation, and gadget multiplicity prefix checking. -/
inductive Pass where
  | signed | range | gadget
  deriving DecidableEq

/-- Exact factor statement required by the original repeated-site scan. -/
def body : Pass → Params → FactorBody
  | .signed, _ => factorBody 0
  | .range, p => fun f _ off _ => (rangeTerm p.1 off f).guard
  | .gadget, p => Gadget.stepBody p.1 p.2.1 p.2.2

/-- Symbolic occurrence index with its counter at lexical index `k`. -/
def index (x : Input) (k : ℕ) : NatExpr :=
  .add (.add (.lit x.1.2.1) (.mul (.index k) (.lit x.1.2.2.2.2))) (.lit x.2.1)

/-- Symbolic block wire offset under the same loop counter. -/
def offset (x : Input) (k : ℕ) : NatExpr :=
  .add (.lit x.1.2.2.1) (.mul (.index k) (.lit x.1.2.2.2.1))

/-- One fully fixed table-printing procedure for each pass. It reads only the local input. -/
noncomputable def printer (mode : Pass) : Statement code (fun x =>
    body mode x.1.1 x.2.2 (index x 0) (offset x 0) (.index 0)) := by
  let ctx := Procedure.first (prodCode paramsCode fieldsCode) (prodCode Nat.bits Typed.factor)
  let params := (Procedure.first paramsCode fieldsCode).comp ctx
  let p₁ := (Procedure.first Nat.bits _).comp params
  let p₂₃ := (Procedure.second Nat.bits _).comp params
  let p₂ := (Procedure.first Nat.bits Nat.bits).comp p₂₃
  let p₃ := (Procedure.second Nat.bits Nat.bits).comp p₂₃
  let bf := (Procedure.second paramsCode fieldsCode).comp ctx
  let start := (Procedure.first Nat.bits _).comp bf
  let tail := (Procedure.second Nat.bits _).comp bf
  let base := (Procedure.first Nat.bits _).comp tail
  let sc := (Procedure.second Nat.bits _).comp tail
  let stride := (Procedure.first Nat.bits Nat.bits).comp sc
  let count := (Procedure.second Nat.bits Nat.bits).comp sc
  let item := Procedure.second (prodCode paramsCode fieldsCode) (prodCode Nat.bits Typed.factor)
  let ord := (Procedure.first Nat.bits Typed.factor).comp item
  let fac := (Procedure.second Nat.bits Typed.factor).comp item
  let loopIndex k := constAddr code (.index k)
  let i k := addAddr (addAddr (litAddr start) (mulAddr (loopIndex k) (litAddr count))) (litAddr ord)
  let o k := addAddr (litAddr base) (mulAddr (loopIndex k) (litAddr stride))
  cases mode with
  | signed => exact factorBodyStmt (idx := fun x => index x 0) (Procedure.constant code Nat.bits 0) fac (o 0) (loopIndex 0)
  | range => exact rangeBodyStmt p₁ fac (o 0)
  | gadget =>
    exact gadgetStepStmt (idx := fun x => index x 0) (off := fun x => offset x 0)
      (copy := fun _ => .index 0) p₁ p₂ p₃ fac (i 1) (o 1)

/-- A uniform bound on the actual native cost and both local port words. Its degree is a
constant of the fixed finite procedure, independent of the directory, wire bank and input order. -/
theorem printer_meter (mode : Pass) : ∃ C j : ℕ, ∀ x : Input,
    (printer mode).meter x ≤ C*((code x).length+1)^j := by
  let p := printer mode
  refine ⟨4*(p.bound.eval 1+1),p.bound.natDegree+1,?_⟩
  intro x
  have hc := p.cost_pow x (Nat.le_refl _)
  have hout := p.output_length_le x
  have hb := Procedure.clock_eval_pow p.bound (code x).length
  have h1 : (code x).length+1 ≤ ((code x).length+1)^(p.bound.natDegree+1) :=
    Nat.le_self_pow (by omega) _
  have h2 : ((code x).length+1)^p.bound.natDegree ≤ ((code x).length+1)^(p.bound.natDegree+1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h3 := Nat.mul_le_mul_left (p.bound.eval 1) h2
  change p.cost x+(code x).length+_+1 ≤ _
  change _ ≤ (code x).length+p.bound.eval (code x).length at hout
  nlinarith only [hc,hout,hb,h1,h3,Nat.zero_le (p.bound.eval 1 * ((code x).length+1)^(p.bound.natDegree+1))]

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end
