module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0417B
public import OAI.Computability.BorderVNP.PlaneProof.S0442
public import OAI.Computability.BorderVNP.PlaneProof.S0476B
public import OAI.Computability.BorderVNP.PlaneProof.S0298
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part05
public import OAI.Computability.BorderVNP.PlaneProof.S0410B
public import OAI.Computability.BorderVNP.PlaneProof.S0475
public import OAI.Computability.BorderVNP.PlaneProof.S0427B
public import OAI.Computability.BorderVNP.PlaneProof.S0375
public import OAI.Computability.BorderVNP.PlaneProof.S0401B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedSewnFragmentSelectedFields

/-! # Native fields of both terminal fragment directories

The grouped port directory determines the original block host on either initial grid.
Each canonical profile broadcast drives both endpoint scans and the public sparse
cable rows, with all numerical fit conditions derived from the original bank cap.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicCapacity Shortening.PreparedBins
open BorderVNP.Epoch BorderVNP.Epoch.Round Packing TeamContraction ParseBatch
open Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts Diagonal.ExternalSew.RowTrace
open EnrichedOuter EnrichedOuter.Boundary TerminalCells Inherited.WorkWords Packing.Inherited Packing.SewnField FieldExport
open VPVNP VPVNP.BurstRAM VPVNP.VerifierNetwork RoutingISA GeometryFrameEncoding DiagonalResidueRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0170 (localRecords_mono)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n copies w T start : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes d : ℕ) (order : Fin (tileCount axes d) ≃ (Fin axes → Deck (d+2)))
    (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    (C : Compiled (fun _ : Fin (tileCount axes d) => copies*inputBlockWidth r n axes d) deep budget cap w)

local notation "tiles" => tileCount axes d
local notation "block" => inputBlockWidth r n axes d
local notation "sh" => boundaryShape S start T
local notation "offs" => flatOffset (compiledOffset S start) T

variable (leaf : Admissible (Good (S := S) (start := start) (shape := boundaryShape S start) (w := w)
    (bits := fun _ : Fin (tileCount axes d) => copies*inputBlockWidth r n axes d) budget) 0)
    (leafRows : ∀ a : Fin (tileCount axes d), (leaf.val.rows.site (leaf.val.pack.layout.attach a)).val = a.val)
    {X : Type} [Fintype X] (base : VerifierNetwork.Frame X (Pins S start (boundaryShape S start) w 0)) (x : X → Bool)
    (initial : base.eval x = leaf.val.words) {b cells reserve : ℕ}
    (widths : ℕ → ℕ) (ord : ∀ j, Machine.Guess S start (fun _ _ => w) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation "Γ" => (X ⊕ Fin reserve) ⊕ Pins S start (boundaryShape S start) w T

variable {np : ℕ} (header : Inherited.WorkWords.Ports np) (port : Fin (tileCount axes d) ↪ Fin np)
    (ranges : WidthRanges S start T w)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (entry : e.Entry → ℕ) (B₀ : ℕ)
    (widthBase : VerifierNetwork.Frame X (OuterWidthPins S start (boundaryShape S start) w 0))
    (old : Inherited.Site.Programs leaf.val.pack.layout)
    (small : (PortTable.mk np port header).Widths (fun _ : Fin (tileCount axes d) => copies*inputBlockWidth r n axes d) w)
    (room : 15*(S.publicProgramFactor^T*B₀)<2^w) (basePorts : header.Reads leaf.val.pack.layout leaf.val.rows.site port)
    (baseCap : PhysicalEpochs.SiteCap leaf.val.route old.bankFields true B₀)
    (baseRead : WidthReads leaf.val old (widthBase.eval x))


include leafRows room baseCap seeds entry in
set_option maxHeartbeats 2200000 in
/-- Any saved terminal returning the actual route and old program extent computes
the complete signed sewing fields, including vacant rows and endpoint validity. -/
theorem compiled_terminalFieldReads (count : (fan S)^T*copies=R+1)
    (number : (Cube D → Deck (EnrichedOuter.depth S start T+1)) ≃ Fin cells)
    (vf : (sh).sites ≤ 2^w) (cf : cells ≤ 2^b) (blockPos : 0<block) (blockSmall : block≤link)
    (wordFit : copies*block < 2^w) (q : (packHistory leaf C.machine.epoch T).Index)
    {Words : Type} [Fintype Words]
    (route : VerifierNetwork.Frame Words (Pins S start (boundaryShape S start) w T))
    (aux : VerifierNetwork.Frame Words (Fin (boundaryShape S start T).sites × Fin w))
    (y : Words → Bool) :
    let s := ((packHistory leaf C.machine.epoch T).term q).val
    let L := flattenPack T s.pack
    let p : FieldExport.Params := ⟨R,r,G.program.length+t,link,block,tiles⟩
    let hp : p.Valid := ⟨blockPos,blockSmall,gridRoom G Fintype.card_pos⟩
    let F := TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := Fintype.card (Cube D))
      (d := EnrichedOuter.depth S start T) (E := (sh).edges) vf cf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*block)
    let src := boundFrame (factorEnum D) number cf route aux
    let lane := groupedLane G tiles Fintype.card_pos ((fan S)^T) copies count
    let hosts := attachedHosts G Fintype.card_pos count L.layout
    let amount := fun u => ((C.machine.terminalPrivatePrograms (C.privateSiteRows port seeds) entry leaf old q) u).program.size
    route.eval y = s.words → WorkWords.Covers s.rows.site amount aux y →
    CellAddressPhysical.Represents (finalLayout p hosts)
      (fun v => number (reduceMove (EnrichedOuter.depth S start T) (s.route.origin v))) amount
      s.rows.site (mergedEdges p hp s.rows.edge) finProdFinEquiv.toEmbedding (FieldExport.fields F p (attachedName offs copies))
      ((withSewnFields src).eval y) ∧
    Fragment.FieldReads L.layout p hp lane hosts s.rows.site s.rows.edge finProdFinEquiv.toEmbedding
      F (attachedName offs copies) FinalTies.routePresent ((withSewnFields src).eval y)
      (fun u => ((C.machine.terminalPrivatePrograms (C.privateSiteRows port seeds) entry leaf old q) u).program.size) := by
  intro s L p hp F src lane hosts amount geo cover
  let rows := C.privateSiteRows port seeds
  let prior := C.machine.terminalPrivatePrograms rows entry leaf old q
  have names (z : Fin ((fan S)^T) × Fin tiles) : (s.rows.site (L.layout.attach z)).val = offs z.1+z.2.val :=
    compiledPack_gridRow C leaf leafRows T le_rfl q z
  have copiesPos : 0 < copies := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at count; omega)
  have oldFit (u : L.layout.Site) : incoming L.layout u < 2^w := by
    have covered := (cover.live u).symm.trans_lt (ParseBatchSort.value_lt _)
    exact (prior u).size.symm.le.trans_lt ((Nat.le_add_left _ _ : (prior u).program.incoming ≤ amount u).trans_lt covered)
  have owner (a : FreeBlock R tiles) : hosts.groupOwner a = L.layout.attach ((teamBlocks _ _ count a.1).1,a.2) := by
    simp only [hosts,attachedHosts,BlockHosts.groupOwner,dite_eq_left a.2.isLt]
    exact congrArg L.layout.attach (Prod.ext rfl (Fin.ext rfl))
  have stagedFit (u : L.layout.Site) : amount u + incoming (finalLayout p hosts) u < 2^w := by
    let data := prior.bankFields
    let tile := reduceMove (EnrichedOuter.depth S start T) (s.route.origin u)
    let test := fun z : L.layout.Site => reduceMove (EnrichedOuter.depth S start T) (s.route.origin z) = tile
    have grouped := grouped_records_of_owner G axes d ((fan S)^T) copies count L.layout hosts owner blockPos blockSmall true
      data.prior data.payload test
    have oldCap := C.machine.terminalPrivatePrograms_bankCap rows entry leaf old true B₀ baseCap q tile
    have single := CellAddresses.wireCapacity_le (finalLayout p hosts) id u data.prior data.payload
    have mono := localRecords_mono (finalLayout p hosts) true data.prior data.payload
      (fun a (ha : id a=u) => congrArg (fun z => reduceMove (EnrichedOuter.depth S start T) (s.route.origin z)) ha)
    have amountCap : amount u ≤ localRecords L.layout true data.prior data.payload test := by
      have h := InheritedBank.payload_incoming_le L.layout data.prior data.payload u test rfl
      exact (Nat.add_le_add (Nat.le_add_right _ _) (prior u).size.le).trans h
    have newBound := single.trans (mono.trans grouped)
    have budgetBound := (Nat.le_add_left _ 1).trans oldCap
    exact (Nat.add_le_add (amountCap.trans budgetBound) (newBound.trans (Nat.mul_le_mul_left 7 budgetBound))).trans_lt (by omega)
  have newFit (u : L.layout.Site) : incoming (finalLayout p hosts) u < 2^w :=
    (Nat.le_add_left _ _).trans_lt (stagedFit u)
  have ready : RouteRows.Ready (factorEnum D) L s.route.flatten s.rows.flatten s.dummy (route.eval y) :=
    geo.symm ▸ ((packHistory leaf C.machine.epoch T).term q).property.ready.flatten
  have checked := TerminalCells.route_represents (factorEnum D) number L s.route.flatten s.rows.flatten s.dummy
    finProdFinEquiv.toEmbedding vf cf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*block)
    (fun z => (groupRow_pair offs z).trans (names z).symm) (fun _ => rfl) (fun _ => wordFit)
    (fun i hi => (hi ⟨finProdFinEquiv.symm i,finProdFinEquiv.apply_symm_apply i⟩).elim)
    route aux y ready amount cover.live cover.hole
  have post := frame_represents p hp L.layout lane hosts _ amount s.rows.site s.rows.edge finProdFinEquiv.toEmbedding F src y
    checked (attachedName offs copies) (attached_name G Fintype.card_pos count L.layout s.rows.site offs names)
    ((Nat.le_mul_of_pos_left _ copiesPos).trans_lt wordFit)
  have previous : (withSewnFields src).eval y ∘ Sum.inl = src.eval y := by
    funext z
    simp only [withSewnFields,VerifierNetwork.Frame.subst_eval,constants_eval,Function.comp_apply,Sum.elim_inl]
  refine ⟨post,?_,?_,Views.EndpointData.of_rep _ _ _ _ _ post,oldFit,newFit,?_,stagedFit,?_⟩
  · simp only [withSewnFields,VerifierNetwork.Frame.subst_eval,constants_eval,Sum.elim_inr]
    rfl
  · rw [previous]
    exact Views.EndpointData.of_rep _ _ _ _ _ checked
  · intro u
    rw [previous]
    exact checked.stage u
  · intro i
    have eq := congrFun previous (FinalTies.routePresent i)
    change (withSewnFields src).eval y (.inl (FinalTies.routePresent i)) = src.eval y (FinalTies.routePresent i) at eq
    rw [eq]
    exact FinalTies.route_present (factorEnum D) number cf L s.route.flatten s.rows.flatten s.dummy route aux y ready i

include leafRows small room basePorts baseCap baseRead seeds entry in
set_option maxHeartbeats 2200000 in
/-- Both raw fragment circuits read the true old and sewn pointers on the selected
history broadcast. Their word bounds follow from the cumulative private program cap. -/
theorem compiled_fragmentFields (count : (fan S)^T*copies=R+1)
    (number : (Cube D → Deck (EnrichedOuter.depth S start T+1)) ≃ Fin cells)
    (vf : (sh).sites ≤ 2^w) (cf : cells ≤ 2^b) (blockPos : 0<block) (blockSmall : block≤link)
    (wordFit : copies*block < 2^w) (q : (packHistory leaf C.machine.epoch T).Index) :
    let s := ((packHistory leaf C.machine.epoch T).term q).val
    let L := flattenPack T s.pack
    let p : FieldExport.Params := ⟨R,r,G.program.length+t,link,block,tiles⟩
    let hp : p.Valid := ⟨blockPos,blockSmall,gridRoom G Fintype.card_pos⟩
    let word := (C.machine.nativeCode leaf base x initial widths ord fit q).val
    let hist := compile C.machine.steps T le_rfl (repeatLeaf (fan S) base T)
    let y := Sum.elim (Sum.elim x word) (fun j => hist.eval
      (Sum.elim x (readProfile (broadcastOrder (fan S) widths ord T) fit word)) (.inl j))
    let F := TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := Fintype.card (Cube D))
      (d := EnrichedOuter.depth S start T) (E := (sh).edges) vf cf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*block)
    let aux := C.nativeWidthColumn header ranges widthBase widths ord fit true
    let src := boundFrame (factorEnum D) number cf (VerifierNetwork.Frame.initial Sum.inr) aux
    let lane := groupedLane G tiles Fintype.card_pos ((fan S)^T) copies count
    let hosts := attachedHosts G Fintype.card_pos count L.layout
    Fragment.FieldReads L.layout p hp lane hosts s.rows.site s.rows.edge finProdFinEquiv.toEmbedding
      F (attachedName offs copies) FinalTies.routePresent ((withSewnFields src).eval y)
      (fun u => ((C.machine.terminalPrivatePrograms (C.privateSiteRows port seeds) entry leaf old q) u).program.size) := by
  intro s L p hp word hist y F aux src lane hosts
  let rows := C.privateSiteRows port seeds
  let prior := C.machine.terminalPrivatePrograms rows entry leaf old q
  let amount := fun u => (prior u).program.size
  have bound : 2*(S.publicProgramFactor^T*B₀)<2^w := by omega
  have cover : WorkWords.Covers s.rows.site amount aux y := C.terminal_native_widths header ranges widthBase widths ord fit port seeds
    entry B₀ x leaf old base initial small bound basePorts baseCap baseRead q true _
  let route := VerifierNetwork.Frame.initial (Sum.inr : Pins S start (boundaryShape S start) w T → Γ)
  have geo : route.eval y = s.words := by
    have projected : route.eval y = output C.machine.steps T le_rfl (repeatLeaf (fan S) base T) x
        (readProfile (broadcastOrder (fan S) widths ord T) fit word) := by funext j; simp [route,y,hist,output]
    exact projected.trans (C.machine.nativeCode_state leaf base x initial widths ord fit q)
  exact (compiled_terminalFieldReads G axes d C leaf leafRows port seeds entry B₀ old room baseCap
    count number vf cf blockPos blockSmall wordFit q route aux y geo cover).2

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenSignedBoxResolution

/-! # Resolution of original signed verification boxes in the frozen packet

The static slot ownership uses the row numbers of the selected seed before
the profile is known. The single protected box at each such original slot
is exactly the ordered factor list printed in that seed's private tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar EnrichedOuter TeamScales
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies header Q : ℕ} (plan : SeedPlan S n r d T copies header Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {key : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation3 (prettyPrint := false) "leaf" => plan.frozenLeaf G order position W tag sites edges ports table x
local notation3 (prettyPrint := false) "geometry" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "seed" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geometry
local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d order position copies).edge
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation3 (prettyPrint := false) "original" v => W.seedStored position tag sites edges ports channels groups v

/-- Every scheduled paid entry and every original pointer, including pointers
with the same bytes on different leaves, resolves to its own ordered boxes
on a genuine public history. All unused destination rows resolve to empty. -/
theorem frozen_signed_boxes_resolved
    (rows : ∀ t ht, (plan.compiled.machine t ht).F.SiteRows) (number : e.Entry → ℕ)
    (q : (packHistory leaf plan.compiled.machine.epoch T).Index) (dir : Directory.Layout)
    (room : 0 < (boundaryShape S (d+1) T).sites) (i : Fin (boundaryShape S (d+1) T).sites) :
    let publicDir := { dir with sites := tiles, entries := (fan S)^T * tiles }
    let bodies := fun j : Fin ((fan S)^T * tiles) => original (order (finProdFinEquiv.symm j).2)
    let final := ((packHistory leaf plan.compiled.machine.epoch T).term q).val
    (scheduledBoxes publicDir rfl number room i).map (CellSparse.Packet.Source.factors bodies) =
      FinalCell.slots final.rows.site (fun v => (plan.compiled.machine.terminalPrivatePrograms rows number leaf seed q v).program.boxes) i := by
  intro publicDir bodies final
  let fine := fun v => (seed v).program.boxes
  let initial := FinalCell.slots (leaf).val.rows.site fine
  have real : BoxRoster.Realizes (leaf).val.rows.site fine initial := by
    constructor
    · intro v
      simp only [initial,FinalCell.slots,Function.partialInv_left (leaf).val.rows.site.injective,Option.elim_some]
    · intro i hole
      have none : Function.partialInv (leaf).val.rows.site i = none := by
        cases h : Function.partialInv (leaf).val.rows.site i with
        | none => rfl
        | some v => exact (hole ⟨v,((leaf).val.rows.site.injective.isPartialInv v i).mp h⟩).elim
      simp only [initial,FinalCell.slots,none,Option.elim_none]
  have named : ∀ j, ((leaf).val.rows.site (order j)).val = j.val := fun j =>
    (Boundary.seedState_rows S G d order position copies table geometry).1 j
  exact scheduledBoxes_resolved publicDir plan.compiled leaf rfl order (fun _ => rfl) named q rows number room seed initial real
    bodies (fun _ => rfl) i

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenTapedInstallation

/-! # The installed original grid on the concrete native tape wiring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d

/-- All public seed words select exactly the grouped grid at the original tape wiring. -/
theorem frozen_leaf_installed :
    (plan.frozenLeaf G order position W tag sites edges ports table x).val.pack.layout =
      (wiredGrid G axes d order position).groupedRepeat
        (fun _ : Fin tiles => GridHosts.inputBlockWidth r n axes d) order copies := rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan


namespace Diagonal.CellEntries.SewnTape

open Crossing Cover Packing Packing.DeckGrid Diagonal.ExternalSew GridHosts TeamContraction
open VPVNP ParseBatch ParseBatchVerifier Prewire
open scoped Classical

variable {D R r pins link k d a regs rw ec width copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {axes : ℕ} (order : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2)))
    (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Installing the actual literal leaves the original grouped grid on exactly the
same slots, for every filled assignment in the chosen native processor program. -/
theorem template_grid_installed (free : Fin (R+1) → Fin r → Fin a → Bool) :
    (wiredGrid (tapeTemplate p fit pins) axes d order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes d) => GridHosts.inputBlockWidth r (k+1) axes d) order copies =
    (wiredGrid (wiring p fit free pins) axes d order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes d) => GridHosts.inputBlockWidth r (k+1) axes d) order copies := rfl

open TeamContraction.ProcessorSlots

/-- Directly at the real RAM wiring, including the interpreter prefix, startup
addresses and pin-dependent payload, the installed original layout is the zero seed's grid. -/
theorem native_grid_installed {pc op routines tail : ℕ} (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc regs op routines) (data : SiteData R r regs op rw tail)
    (fits : fitsWith physical regs op r rw tail R link (k+1) ec) :
    (wiredGrid (tapeTemplate (regs:=regs) (w:=rw) (e:=ec) (width:=rw+1)
      (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r op regs rw (k+1)+1+tail)) physical fits pins)
      axes d order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes d) => GridHosts.inputBlockWidth r (k+1) axes d) order copies =
    (wiredGrid (wiringWith physical P data pins link (k+1) ec fits) axes d order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes d) => GridHosts.inputBlockWidth r (k+1) axes d) order copies := by
  rw [wiringWith_enriched]
  exact template_grid_installed physical fits order position (data.enrichedFree physical P (k+1) ec link)

end Diagonal.CellEntries.SewnTape

end BorderVNP
end Computability
end OAI

end
