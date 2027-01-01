module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0402
public import OAI.Computability.BorderVNP.PlaneProof.S0402B
public import OAI.Computability.BorderVNP.PlaneProof.S0371
public import OAI.Computability.BorderVNP.PlaneProof.S0318

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveExteriorRoutes

/-! # Eliminating the entire physical exterior at a fixed positive source header

The common header occupies every unordered block. The incoming deliveries, relay
legs, co-owned route choices and unused zeros are then forced by the actual shared
row words. The equivalence retains these words even when a subsequent stage returns
field or signed value zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge) (L : WireLayout (R+1) r link)
variable (tab : TableLayout) (row : ℕ → TableRow) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
variable (guess : Fin (R+1) → ℕ → Bool) (g : SharedRows.Layout)
variable {axes groups blocks K h : ℕ} (decl : LengthDeclaration axes groups)
variable (fixed : Block (R+1)) (header : List Bool) (len : header.length = L.header)

/-- Exterior assignments on which every block carries the specified exact list. -/
abbrev HeaderExterior (L : WireLayout (R+1) r link) (header : List Bool) :=
  {ext : Exterior R r link → Bool // ∀ b, JointHeader.observed L ext b = header}

/-- The full list observed at every block of the constructed canonical exterior. -/
theorem observed_exterior (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) (b : Block (R+1)) :
    JointHeader.observed L (JointHeader.exterior L header len payload) b = header := by
  unfold JointHeader.observed
  rw [JointHeader.exterior_header]
  apply List.ext_getElem (by simp [len])
  intro j hj _
  simp only [List.getElem_ofFn,JointHeader.headerBits]

private theorem exterior_congr {xs ys : List Bool} {hx : xs.length = L.header} {hy : ys.length = L.header}
    (eq : xs=ys) (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) :
    JointHeader.exterior L xs hx payload = JointHeader.exterior L ys hy payload := by subst ys; rfl

set_option quotPrecheck false in
local notation "Raw" => {z : Symbols groups → List Bool // ∀ p, (z p).length = SharedRows.reserved blocks K h decl p}
set_option quotPrecheck false in
local notation "Admitted" x => {z : Symbols groups → List Bool // RouteWords (G:=G) (ext:=Subtype.val x) (L:=L)
  (D:=D) (pp:=pp) (lp:=lp) (guess:=guess) (tab:=tab) (row:=row) (g:=g) (blocks:=blocks) (K:=K) (h:=h) (decl:=decl) fixed z}

/-- Exactly one exterior can carry a fixed family of routed shared words. Summing
over all complete exteriors with this source header therefore introduces no factor. -/
noncomputable def exteriorRouteWordsEquiv (len : header.length = L.header) :
    (Σ x : HeaderExterior L header, Admitted x) ≃ Raw := by
  let payload := fun (z : Symbols groups → List Bool) => tab.recordPayload (N:=R+1) row
    (G.assignedRows guess D pp lp fun i => assignedShared g z i.val)
  let ext := fun z : Raw => JointHeader.exterior L header len (payload z.val)
  have common (z : Raw) : ∀ b, JointHeader.observed L (ext z) b = header :=
    observed_exterior L header len (payload z.val)
  let choose := fun z : Raw => (⟨ext z,common z⟩ : HeaderExterior L header)
  let embed (z : Raw) : Admitted (choose z) := by
    refine ⟨z.val,z.property,?_⟩
    change JointHeader.exterior L header len (payload z.val) = JointHeader.exterior L
      (JointHeader.observed L (ext z) fixed) _ (payload z.val)
    exact (exterior_congr L (common z fixed) (payload z.val)).symm
  refine { toFun := fun a => ⟨a.2.val,a.2.property.1⟩
           invFun := fun z => ⟨choose z,embed z⟩
           left_inv := ?_
           right_inv := fun _ => rfl }
  rintro ⟨x,z⟩
  have forced := z.property.2
  change x.val = JointHeader.exterior L (JointHeader.observed L x.val fixed) _ (payload z.val) at forced
  have same : choose ⟨z.val,z.property.1⟩ = x := Subtype.ext ((forced.trans (exterior_congr L (x.property fixed) (payload z.val))).symm)
  apply Sigma.ext same
  let raw : Raw := ⟨z.val,z.property.1⟩
  change HEq (embed raw) z
  apply (Subtype.heq_iff_coe_eq (a1:=embed raw) (a2:=z) ?_).mpr
  · rfl
  · intro word
    rw [show choose raw = x from same]

/-- The inverse constructs the entire literal shared assignment from the source
header and all scheduled data, including zero padding and both relay legs. -/
theorem exteriorRouteWordsEquiv_symm (z : Raw) :
    ((exteriorRouteWordsEquiv G L tab row D pp lp guess g decl fixed header len).symm z).1.val =
      cubeExterior G L tab row D pp lp guess g z.val header len := rfl

/-- A length-correct list of shared row words has the finite cardinality of the
specified binary positions, including empty rows. -/
@[instance_reducible] noncomputable def routeRowWordFintype : Fintype Raw := by
  let positions := (p : Symbols groups) → Fin (SharedRows.reserved blocks K h decl p) → Bool
  let e : Raw ≃ positions := {
    toFun := fun z p j => (z.val p)[j.val]'(j.isLt.trans_eq (z.property p).symm)
    invFun := fun z => ⟨fun p => List.ofFn (z p),fun _ => List.length_ofFn⟩
    left_inv := fun z => Subtype.ext (funext fun p => by
      apply List.ext_getElem (List.length_ofFn.trans (z.property p).symm)
      intro i _ _
      simp only [List.getElem_ofFn])
    right_inv := fun z => funext fun p => funext fun i => by simp only [List.getElem_ofFn] }
  exact Fintype.ofEquiv positions e.symm

/-- After the actual native programs are initialized on their own exterior, all
joint route traces at this header are indexed by the raw selector/crossing words.
The inverse is the real simultaneous native replay, including all co-owned choices. -/
noncomputable def exteriorNativeRoutesEquiv (len : header.length = L.header) {pin : Fin d → Bool} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {dst ib hb sb : Fin (R+1) → ℕ} {src : HeaderExterior L header → Fin (R+1) → ℕ → ℕ}
    {group : Fin groups → Fin (R+1)} {anchor : Fin (R+1)}
    (pub : HeaderExterior L header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8)
    (regs : HeaderExterior L header → Fin (R+1) → Bank w) (before : HeaderExterior L header → Fin (R+1) → Memory w)
    (initialized : ∀ x : HeaderExterior L header, SharedRoutePrepared G pin x.val L D pp lp owner origin stride tab row (pub x) (before x) dst ib hb sb guess)
    (copies : ∀ x : HeaderExterior L header, ReturnedHeaders G pin x.val L w) (emitted : ∀ x u, g.Emitted (src x u) (readings (before x u)))
    (fitted : ∀ x u, g.Fits w (src x u)) (records : tab.records = g.records)
    (count : tab.count = g.dataCount+g.groups.choose 2) (dataCount : (D.directory pp lp).length = g.dataCount)
    (room : g.banks+g.stride*g.groups^2 ≤ 2^w) (frame : ∀ x, SymbolFrame g (src x anchor) blocks K h decl group) :
    (Σ x : HeaderExterior L header, ∀ u, Returns route (pub x u) (mac x u) (regs x u) (before x u)) ≃ Raw :=
  (Equiv.sigmaCongrRight fun x => (initialized x).routeWordsEquiv (copies x) fixed (mac x) (regs x)
    (emitted x) (fitted x) records count dataCount room (frame x)).trans
    (exteriorRouteWordsEquiv G L tab row D pp lp guess g decl fixed header len)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReturnedRouteState

/-! # The returned route's named records, frames and destination rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube Physical Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w}
    {before : Fin (R+1) → Memory w} {dst ib hb sb : Fin (R+1) → ℕ}
    {guess : Fin (R+1) → ℕ → Bool}
    (input : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (regs : Fin (R+1) → Bank w)
    (z : ∀ u, Returns route (pub u) (mac u) (regs u) (before u))
    {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}

include input in
/-- Keep the RAM, opcode library and register files of the very same
returning route when installing its delivered physical words. The row
decoder is evaluated on its actual destination memory. -/
theorem SharedRoutePrepared.ownedDelivery
    (emitted : ∀ u, g.Emitted (src u) (readings (before u))) (fitted : ∀ u, g.Fits w (src u))
    (records : tab.records=g.records) (count : tab.count=g.dataCount+g.groups.choose 2)
    (room : g.banks+g.stride*g.groups^2≤2^w) :
    ∃ (H : Fin (R+1) → TeamHistory w) (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H
        (fun u => G.pinLayout u (ib u) (hb u) (sb u))),
      f.table=tab ∧ f.row=row ∧ f.before=(fun u => readings (before u)) ∧ SharedWriters f g src ∧
      (∀ u, (H u).pub=pub u ∧ (H u).macros=mac u ∧ (H u).history.val.2=(z u).val.2) ∧
      (∀ u, Pins.SubstitutionAt (G.pinLayout u (ib u) (hb u) (sb u)) (guess u) (H u).initial) ∧
      ∀ {a : ℕ} (group : Fin a → Fin (R+1)), f.receivedRows g group =
        readRouteRows row g group (fun u => (z u).val.2.2) := by
  obtain ⟨H,f,ft,fr,fb,real⟩ := exists_delivery_of_routes tab row pub mac regs before _ z
    input.allocated input.ordered input.rowFit input.teams input.widths input.base input.fields input.records
    dst ib hb sb input.frame input.fit input.capacity input.physical input.inputBefore input.written
  have writer : SharedWriters f g src :=
    ⟨fun u => fb ▸ emitted u,fitted,ft ▸ records,ft ▸ count,room⟩
  have pinned (u : Fin (R+1)) :
      Pins.SubstitutionAt (G.pinLayout u (ib u) (hb u) (sb u)) (guess u) (H u).initial := by
    intro j hj
    change j < (G.pinLayout u (ib u) (hb u) (sb u)).count at hj
    have bound := input.subBefore u
    have same := (real u).2.2.1.before_records input.ordered (by omega : ib u+j < tab.records)
    exact (Fin.ext same).trans (input.substituted u j hj)
  refine ⟨H,f,ft,fr,fb,writer,fun u => ⟨(real u).2.2.2.2.1,(real u).2.2.2.2.2.1,(real u).1⟩,pinned,?_⟩
  intro a group
  funext i
  simp only [ReturnedDelivery.receivedRows,readRouteRows,sharedIndex,fr,
    show (H (group i.val.1)).history.val.2.2=(z (group i.val.1)).val.2.2 from congrArg Prod.snd (real _).1]

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalPublicTerms

/-! # Contracting the independent private work in each received public term

Once the epoch, selector words and the delivered and co-located payloads
are fixed, the finite-field validator and scalar calls can sum each cell's
private work independently. The selected scalar table entries at cube
vertices are then read in the actual team visit order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube Cube.Physical Cube.Scatter.Assignment Physical.NativeAssignments
open FiniteEvaluator.CubeVisits
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S)

/-- The checked words at the interface between routed data preparation
and the independent owned-cell private computations. -/
abbrev Public (R : ℕ) :=
  {z : Routed.Words L.dimension L.alphabet (Fin (R+1)) // Routed.Accepts L.bitWidth L.supply (V.owners R) z}

/-- Recovered selected packets and physically routed bits for a public word. -/
noncomputable def readPublic (R : ℕ) (z : V.Public R) := (Routed.wordsEquiv (V.owners R) L.bitWidth L.supply).symm z

/-- The assigned public factor after summing all genuine private cell work. -/
noncomputable def publicValue (R : ℕ) (x : Ports bits) (z : V.Public R) : F :=
  let q := V.readPublic R z
  (if FieldSiteDirectory.pinsPass L (V.owners R) q then
    ∏ c, ∑ g, S.rawCell L V.siteID (V.owners R) x q c g else 0) *
      cubeTermWeight L.table (fun _ _ => 1) (FieldSiteDirectory.cubeInputs L (V.owners R) q)

/-- Full scalar contraction over only the public and delivered choices,
with all signed and field-valued local work summed in its own physical cell. -/
theorem value_eq_public (R : ℕ) (x : Ports bits) :
    let e := Routed.wordsEquiv (V.owners R) L.bitWidth L.supply
    letI := Fintype.ofEquiv _ e
    N.value T x = ∑ z : V.Public R, V.publicValue R x z := by
  intro e
  let : Fintype (V.Public R) := Fintype.ofEquiv _ e
  rw [S.value_eq_raw_sum L V.siteID (V.owners R) x,Fintype.sum_prod_type]
  refine Eq.trans ?_ (e.symm.sum_comp (fun q =>
    (if FieldSiteDirectory.pinsPass L (V.owners R) q then
      ∏ c, ∑ g, S.rawCell L V.siteID (V.owners R) x q c g else 0) *
        cubeTermWeight L.table (fun _ _ => 1) (FieldSiteDirectory.cubeInputs L (V.owners R) q))).symm
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro q _
  exact S.sum_flat_cells L V.siteID (V.owners R) x q

/-- The true owner of a host cell at the physically chosen coordinate. -/
noncomputable def cellOwner (R : ℕ) (z : V.Public R) (c : L.Cell) : Fin (R+1) :=
  let q := V.readPublic R z
  V.owners R q.1 (L.label c (chosen L.bitWidth L.supply q.1))

/-- Product of the contracted host cells and all cube scalar visits of one
team, in the actual owned-vertex enumeration. -/
noncomputable def ownedPublicValue (R : ℕ) (entry : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
    (x : Ports bits) (z : V.Public R) (u : Fin (R+1)) : F :=
  let q := V.readPublic R z
  let a := FieldSiteDirectory.cubeInputs L (V.owners R) q
  let visits := teamList (chosen L.bitWidth L.supply q.1) L.blocks (V.owners R q.1) u
  (∏ c : {c : L.Cell // V.cellOwner R z c = u}, ∑ g, S.rawCell L V.siteID (V.owners R) x q c.val g) *
    ∏ j : Fin visits.length, selected entry a visits[j]

/-- Every physical team contributes its host cells and cube vertices once
at the selected public word. Any failing unused-bit test contributes zero. -/
theorem public_eq_owned (R : ℕ) (entry : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
    (same : ∀ p, L.table p = entry) (x : Ports bits) (z : V.Public R) :
    V.publicValue R x z =
      if FieldSiteDirectory.pinsPass L (V.owners R) (V.readPublic R z) then
        ∏ u, V.ownedPublicValue R entry x z u else 0 := by
  let q := V.readPublic R z
  let a := FieldSiteDirectory.cubeInputs L (V.owners R) q
  unfold publicValue
  dsimp only
  split_ifs with hp
  · simp only [ownedPublicValue,Finset.prod_mul_distrib]
    apply congrArg₂ (· * ·)
    · exact (Fintype.prod_fiberwise (V.cellOwner R z) (fun c => ∑ g, S.rawCell L V.siteID (V.owners R) x q c g)).symm
    · have ht : L.table = fun _ => entry := funext same
      rw [ht]
      exact (cube_product (chosen L.bitWidth L.supply q.1) (V.owners R q.1) entry a).symm
  · exact zero_mul _

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRetainedReportUse

/-! # Physical use values in the chronological owned report ledger

Invert the real cell/bundle order, recover the selected original source and
copy, and read the corresponding power bit from the prewired witness.
The layout of every source bundle is the actual padded seed layout.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports Inherited
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {N leaves : ℕ} (origin : Fin N ≃ Fin leaves × (Fin q → Deck (depth+2)))
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s) (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    {copies : ℕ} (slot base : Fin N → ℕ) (bank : Fin N → ℕ → Bool)

/-- Equality used by the original routed deck's incidence and hidden wire read. -/
noncomputable local instance reportDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

local notation "cap₀" => seedSiteCapacity n r q depth
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)

/-- The report source at its original bundle ordinal, with its true opaque
body, host base, multiplicity and selected fine assignment. -/
noncomputable abbrev retainedBundle (j : Fin N) : ReportBundle :=
  W.seedUseBundle position code sites edges ports channels groups (origin j).2 (slot j) (base j) copies (bank j)

/-- Relative report suffix at a named original bundle ordinal. -/
noncomputable abbrev retainedReportStart (j : Fin N) := 3*cap₀+incoming (W.seedGrouped position) (origin j).2

local notation "bs₀" => W.retainedBundle (copies := copies) position origin code sites edges ports channels groups slot base bank
local notation "start₀" => W.retainedReportStart position origin
local notation "marks₀" => W.reportMark position origin code sites edges ports start₀ bs₀ (fun _ => rfl)
variable {Gadget : Type} (hidden : Fin leaves → Fin copies → W.Hidden position)
    (cables : Fin leaves → Fin copies → (W.seedGrid position).Assignment)
    (exterior : Fin leaves → Fin copies → Ports (fun _ : Fin r × Fin (publicWidth G) => 1))

/-- The exact formal power bit at the original site's own cell and copy,
on a complete hidden, cable and exterior assignment of that leaf. -/
noncomputable def retainedPower (i : Fin copies) (v : Fin leaves × WeightSites n g r d) : Bool :=
  let words := W.seedWords (Gadget := Gadget) position (hidden v.1 i)
  words.selected (words.site ((),v.2)) (fun e => cables v.1 i e.val) (fun p => exterior v.1 i p.val) ((),v.2)

local notation "power₀" => W.retainedPower (Gadget := Gadget) position hidden cables exterior
variable (readFine : ∀ (j : Fin N) (i : Fin copies) k, bank j (base j+i.val*(W.seedUseHeader position (origin j).2 (slot j) (base j) copies).stride+k.val) =
    physicalBits (cell position W.route) position (hidden (origin j).1 i) (routedPacking position W.route (fun _ => le_rfl)) edges ports (origin j).2
      (fun e => cables (origin j).1 i e.val) (fun p => exterior (origin j).1 i p.val) k)
variable (alive : ∀ (j : Fin N) (i : Fin copies),W.seedTags (Gadget := Gadget) position (hidden (origin j).1 i)
    (origin j).2 (fun e => cables (origin j).1 i e.val) (fun p => exterior (origin j).1 i p.val) ≠ 0)
include readFine alive

set_option maxHeartbeats 1600000 in
/-- The actual retained site's bank bit equals the formal bit at the recovered
power slot, with the source's true physical owner and copy. -/
theorem retained_source_bit (j : Fin N) (k : Fin (bs₀ j).positions.length) (i : Fin copies) :
    (bs₀ j).uses (finProdFinEquiv (k,i)) = power₀ i (marks₀ j k).val := by
  let u := W.sidecarEquiv position code sites edges ports (origin j).2 (start₀ j) k
  let z := hidden (origin j).1 i
  let words := W.seedWords (Gadget := Gadget) position z
  let get (v : (W.seedGrid position).Site) := words.selected v (fun e => cables (origin j).1 i e.val)
    (fun p => exterior (origin j).1 i p.val) ((),u.val)
  have source := W.seedUseBundle_selected position code sites edges ports channels groups (origin j).2
    (slot j) (base j) copies z (fun e => cables (origin j).1 i e.val) (fun p => exterior (origin j).1 i p.val)
    (bank j) i k (readFine j i) (alive j i)
  apply source.trans
  exact congrArg get u.property.symm

variable {C : ℕ} (owner : Fin N → Fin C) (team : Fin C → ℕ) (current : ℕ)
    {l : ReportLayout} (cs : List (ReportCell l)) (cells : Fin cs.length ≃ {c : Fin C // team c = current})
    (grouped : ∀ i : Fin cs.length, cs[i].bundles = (BundleDirectory.sourceRows owner (cells i).val.val).map
      (W.retainedBundle (copies := copies) position origin code sites edges ports channels groups slot base bank))
local notation "source₀" => W.reportUseEquiv position origin code sites edges ports start₀ bs₀ (fun _ => rfl)
  owner team current cs cells grouped (fun _ => rfl)

/-- The chronological native occurrence reads the exact selected formal
prewired power bit after recovering the true original leaf and copy. -/
theorem reportUse_selected (u : UseOccurrence cs) :
    let a := source₀ u
    cs[u.1].bundles[u.2.1].uses u.2.2 = power₀ a.1 a.2.val :=
  ownedUse_bit cs owner team current cells bs₀ grouped (W.weightRow position origin) (fun _ => rfl) marks₀
    power₀ (fun j k i => W.retained_source_bit position origin code sites edges ports channels groups slot base bank
      hidden cables exterior readFine alive j k i) u

/-- The actual chronological operand is ready for the native ledger's
permutation theorem: its coordinate and binary increment are both recovered
from the same retained source/copy and true prewired selected bit. -/
theorem reportUse_pair (u : UseOccurrence cs) :
    let a := source₀ u
    occurrencePair cs u = (code a.2.val.2.1,if power₀ a.1 a.2.val then 2^a.2.val.2.2.val else 0) := by
  intro a
  have fields := W.reportUse_fields position origin code sites edges ports start₀ bs₀ (fun _ => rfl)
    owner team current cs cells grouped (fun _ => rfl) u
  have selected := W.reportUse_selected position origin code sites edges ports channels groups slot base bank
    hidden cables exterior readFine alive owner team current cs cells grouped u
  unfold occurrencePair ReportBundle.usePair
  rw [fields.1,fields.2,selected]

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end
