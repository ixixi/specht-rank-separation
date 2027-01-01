module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0396
public import OAI.Computability.BorderVNP.PlaneProof.S0383
public import OAI.Computability.BorderVNP.PlaneProof.S0346
public import OAI.Computability.BorderVNP.PlaneProof.S0246
public import OAI.Computability.BorderVNP.PlaneProof.S0274
public import OAI.Computability.BorderVNP.PlaneProof.S0326
public import OAI.Computability.BorderVNP.PlaneProof.S0391
public import OAI.Computability.BorderVNP.PlaneProof.S0370
public import OAI.Computability.QuantumFactoring.RawListRange
public import OAI.Computability.BorderVNP.PlaneProof.S0395
public import OAI.Computability.BorderVNP.PlaneProof.S0393

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSewnTrackedPowerRead

/-! # Reading the original terminal power word from its actual sewn cube path

A routed cable may expose different bits to its two endpoint sites. The pullback
therefore extends the words at the chosen host only. It reassembles the exterior
cables and the delivered grouped free fields before zero-padding unused lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing CellEntries BorderVNP.Cube BorderVNP.Cube.Physical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0277 (extendWires)
open scoped Classical
set_option maxHeartbeats 1800000

section Sewing

variable {D n d blocks b h K s exp : ℕ} {A Fine Free Cable Group Cell Team Param Gadget : Type}
    [Fintype Cable] [DecidableEq Cell] [Fintype Team] [Fintype Param]
    {bits : A → ℕ} {cwidth : Cable → ℕ} (N : Network D A bits) (fine : Fine ↪ Σ a, Fin (bits a))
    (B : Bundle (FineView.layout N fine) Free Cable cwidth) (width : Group → ℕ)
    (lane : Free ↪ Σ g, Fin (width g)) (owner : Group → N.Site)
    (aligned : ∀ f, owner (lane f).1 = B.layout.attach f)
    (t : Tracked Team Param Gadget exp N) {cell : N.Site → Cell}

variable (slot : LiveBit (B.layout.packExternal width owner) cell ↪ Slot n d blocks (h*b)) (a : Physical.Path (B.layout.packExternal width owner) cell n d blocks b h K s)
    (bank : Ports width)

/-- The original incident cables and free words obtained from one actual sewn
host, including the chosen path's own half of every externally sewn cable. -/
noncomputable def sewnPathPowerInput (v : N.Site) : PowerInput N :=
  let z := extendWires (B.layout.packExternal width owner) v (pathEdges slot a v)
  let external := Network.readExternal width lane bank
  ⟨fun e => z (.inl e),FineView.extend fine (B.joined external (fun e => z (.inr e)))⟩

/-- Free grouping, exterior sewing and fine-slot extraction preserve the selected
unary bit on the specified path, even when the opposite endpoint has a different
value. Both readings take place at the tracked slot's own host. -/
theorem sewn_localUse (w : PowerSlot Team Param exp) :
    ((B.tracked (FineView.tracked N fine t)).packExternal width lane owner aligned).words.localUse (pathEdges slot a) (fun _ f => bank f.val) w.1 w.2.1 w.2.2 =
      t.powerRead w (sewnPathPowerInput N fine B width lane owner slot a bank (t.words.site w)) := by
  let v := t.words.site w
  let z := extendWires (B.layout.packExternal width owner) v (pathEdges slot a v)
  let free := Network.readExternal width lane bank
  have hz : (fun e : Packing.Inherited.Incident (B.layout.packExternal width owner) v => z e.val) = pathEdges slot a v := by
    funext e j
    simp only [z,extendWires,dite_eq_left e.property]
  have hl := congrArg (fun edges => ((B.tracked (FineView.tracked N fine t)).packExternal width lane owner aligned).words.selected v edges (fun f => bank f.val) w) hz
  exact hl.symm.trans (congrFun (B.read (FineView.tables N fine t.words.selected) z free v) w)

/-- Changing unused delivered words keeps the complete reconstructed terminal
input at each chosen host, with every asymmetric path endpoint held fixed. -/
theorem sewnPathPowerInput_congr (other : Ports width) (v : N.Site)
    (agree : ∀ f, bank (lane f).1 (lane f).2 = other (lane f).1 (lane f).2) :
    sewnPathPowerInput N fine B width lane owner slot a bank v =
      sewnPathPowerInput N fine B width lane owner slot a other v := by
  have same : Network.readExternal width lane bank = Network.readExternal width lane other := by
    funext f _
    exact agree f
  unfold sewnPathPowerInput
  rw [same]

end Sewing


section Enriched
open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)
    {Team Param Gadget Hidden : Type} [Fintype Team] [Fintype Param] {exp : ℕ}
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

/-- Enumerate the nested original team owners of the tagged terminal. -/
noncomputable local instance sewnPowerTeam {j : ℕ} : Fintype (Port (fan S) Team j) := Replay.batchFinite (fan S) Team j


set_option synthInstance.maxSize 4000
set_option maxRecDepth 6000

variable (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth) (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((fan S)^T) → Hidden) {cn cd blocks cb ch ck cs : ℕ} {Cell : Type} [DecidableEq Cell]
    {cell : (enrichedSewnLayout G axes gridDepth order position count M bottom installed q).Site → Cell}
    (slot : LiveBit (enrichedSewnLayout G axes gridDepth order position count M bottom installed q) cell ↪ Slot cn cd blocks (ch*cb))
    (a : Physical.Path (enrichedSewnLayout G axes gridDepth order position count M bottom installed q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth))

/-- The local terminal cable and port assignments for one actually attained sewn
cube host. Its original nested external words use the inverse copy flattening. -/
noncomputable def enrichedPathPowerInput (v : ((packHistory bottom M.epoch T).term q).val.pack.layout.Site) :
    PowerInput ((packHistory bottom M.epoch T).term q).val.pack.layout :=
  let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  let fine := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos ((fan S)^T) copies count
  let room := GridHosts.gridRoom G (show 0 < GridHosts.tileCount axes gridDepth from Fintype.card_pos)
  let old := sewnPathPowerInput L fine h.bundle (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
    GridHosts.inputBlockWidth r n axes gridDepth) (freeLane hg room) h.groupOwner slot a bank v
  ⟨old.edges,nestedPorts _ (fan S) T old.ports⟩

/-- The selected bit of the genuine enriched exterior path reads the pre-sewing
terminal's unary slot on this same path's old cables and supplied free fields. -/
theorem enrichedSewn_localUse (w0 : PowerSlot (Port (fan S) Team T) Param exp) :
    let t0 := EnrichedOuterReplay.terminal M y hy pos bottom base q z
    (enrichedSewnTerm G axes gridDepth order position count M bottom installed y hy pos base hg q z).words.localUse
      (pathEdges slot a) (fun _ f => bank f.val) w0.1 w0.2.1 w0.2.2 =
      t0.powerRead w0 (enrichedPathPowerInput G axes gridDepth order position count M bottom installed hg q slot a bank
        (t0.words.site w0)) := by
  let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  let fine := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos ((fan S)^T) copies count
  let room := GridHosts.gridRoom G (show 0 < GridHosts.tileCount axes gridDepth from Fintype.card_pos)
  let tag := EnrichedOuterReplay.terminal M y hy pos bottom base q z
  exact sewn_localUse L fine h.bundle (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
    GridHosts.inputBlockWidth r n axes gridDepth) (freeLane hg room) h.groupOwner (h.groupAligned hg room)
    tag.flat slot a bank w0

omit [DecidableEq Cell] in
/-- The processor team reading the sewn unary bit is the selected owner of its
actual retained original host cell on this very cube path. -/
theorem enrichedSewn_power_owner {Owner : Type} (label : Cell → Label (cn+1) cd) (team : Fin cd → Owner)
    (w0 : PowerSlot (Port (fan S) Team T) Param exp) :
    let old := portEquiv (fan S) Team T w0.1
    pathOwner label team a (.inl ((enrichedSewnTerm G axes gridDepth order position count M bottom installed
      y hy pos base hg q z).words.site w0)) =
      team (label (cell ((enrichedOuterHosts M bottom q).site ⟨old.1,(base (z old.1)).words.site (old.2,w0.2)⟩))
        (chosen cb cs a.2.2.2.1)) := by
  exact congrArg (fun v => team (label (cell v) (chosen cb cs a.2.2.2.1)))
    (EnrichedOuterReplay.terminal_power_site y hy pos M bottom base q z w0)

/-- The actual path reconstructs the same old terminal wires and grouped words
when two supplied free buffers agree on every emitted literal and pin lane. -/
theorem enrichedPathPowerInput_congr
    (other : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth))
    (agree : ∀ f, let field := freeLane hg (GridHosts.gridRoom G Fintype.card_pos) f
      bank field.1 field.2 = other field.1 field.2)
    (v : ((packHistory bottom M.epoch T).term q).val.pack.layout.Site) :
    enrichedPathPowerInput G axes gridDepth order position count M bottom installed hg q slot a bank v =
      enrichedPathPowerInput G axes gridDepth order position count M bottom installed hg q slot a other v := by
  let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  let fine := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos ((fan S)^T) copies count
  let room := GridHosts.gridRoom G (show 0 < GridHosts.tileCount axes gridDepth from Fintype.card_pos)
  have he := sewnPathPowerInput_congr L fine h.bundle (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
    GridHosts.inputBlockWidth r n axes gridDepth) (freeLane hg room) h.groupOwner slot a bank other v agree
  exact congrArg (fun inp : PowerInput L =>
    (⟨inp.edges,nestedPorts _ (fan S) T inp.ports⟩ : PowerInput ((packHistory bottom M.epoch T).term q).val.pack.layout)) he

open RoutingISA RoutingISA.Transmission RoutingISA.Pins VPVNP.BurstRAM
variable {word entries desc origin stride : ℕ} {inputPin : Fin pins → Bool} {ext : Exterior R r link → Bool}
    {wire : Routing.WireLayout (R+1) r link} {pp lp : ℕ → ℕ × ℕ} {own : ℕ → Fin (R+1)}
    {H : Fin (R+1) → TeamHistory word} {ib hb sb : Fin (R+1) → ℕ}
    (delivery : ReturnedDelivery G inputPin ext wire
      (freeDirectory R r (G.program.length+t) link (GridHosts.tileCount axes gridDepth)
        (GridHosts.inputBlockWidth r n axes gridDepth) entries desc)
      pp lp own origin stride H (fun u => G.pinLayout u (ib u) (hb u) (sb u)))
    (pin : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (G.pinLayout u (ib u) (hb u) (sb u)) (extendGuess pin) (H u).initial)

include delivery subst in
/-- The bit observed at this sewn path's host on the returning machine memories
is the pre-sewing terminal bit with the canonical substituted pin and literal
lanes. No equality of two distinct cable endpoint reads is required. -/
theorem enrichedSewn_received_localUse (w0 : PowerSlot (Port (fan S) Team T) Param exp) :
    let t0 := EnrichedOuterReplay.terminal M y hy pos bottom base q z
    let received := receivedBank (V := GridHosts.tileCount axes gridDepth) (g := GridHosts.inputBlockWidth r n axes gridDepth)
      lp own origin stride H
    let fixedBank := canonicalBank (G := G) hg (GridHosts.gridRoom G Fintype.card_pos) pin
    (enrichedSewnTerm G axes gridDepth order position count M bottom installed y hy pos base hg q z).words.localUse
      (pathEdges slot a) (fun _ f => received f.val) w0.1 w0.2.1 w0.2.2 =
      t0.powerRead w0 (enrichedPathPowerInput G axes gridDepth order position count M bottom installed hg q slot a fixedBank
        (t0.words.site w0)) := by
  intro t0 received fixedBank
  have read := enrichedSewn_localUse G axes gridDepth order position count M bottom installed y hy pos base hg q z slot a received w0
  have same := enrichedPathPowerInput_congr G axes gridDepth order position count M bottom installed hg q slot a received fixedBank
    (received_used hg (GridHosts.gridRoom G Fintype.card_pos) delivery pin subst) (t0.words.site w0)
  exact read.trans (congrArg (t0.powerRead w0) same)

end Enriched

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorLoads

/-! # Actual per-team width of the native sparse cable and live-delivery stream -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open RoutingISA SparseExterior Packing.Directory Crossing Packing.CellAddresses BorderVNP.Cube Cube.Physical Cube.TeamRowClock
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0278 (incidence)
open scoped Classical

/-- Bit volume physically copied by the RLE encoder for a single list of nonempty intervals. -/
def activeWidth (ss : List Span) := (ss.map (fun s => s.bits.length)).sum

private def pay (cells : Finset ℕ) (q : Quad) := if q.cell∈cells then q.width else 0

private theorem count_selected (cells : Finset ℕ) (qs : List Quad) (data : ℕ → ℕ → Bool) :
    (∑ c ∈ cells, activeWidth (spans qs data c))=(qs.map (pay cells)).sum := by
  induction qs with
  | nil => simp [spans,activeWidth]
  | cons q qs ih =>
    have item (c : ℕ) : activeWidth (spans (q::qs) data c) =
        (if c=q.cell then q.width else 0)+activeWidth (spans qs data c) := by
      by_cases eq : q.cell=c
      · subst c; simp [spans,activeWidth,Quad.span]
      · simp [spans,activeWidth,Quad.span,eq,Ne.symm eq]
    simp only [item,Finset.sum_add_distrib,ih,List.map_cons,List.sum_cons,pay]
    simp

private def optPay (cells : Finset ℕ) : Option Quad → ℕ
  | none => 0
  | some q => pay cells q

private theorem filter_pay {α : Type*} (cells : Finset ℕ) (xs : List α) (f : α → Option Quad) :
    ((xs.filterMap f).map (pay cells)).sum = (xs.map (fun x => optPay cells (f x))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : f x <;> simp [e,ih,optPay]

private theorem range_pay (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [←ExactQuantumFactoring.ofFn_val_range,List.map_ofFn,List.sum_ofFn]
  rfl

variable {z C m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network z P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (l : HostScatter.Layout) (mem : ℕ → ℕ) (rect : CableRows N cell edgeID portID l mem)

include rect in
private theorem cable_charge (cells : Finset ℕ) (side : Bool) :
    (((List.range l.count).filterMap (cable l mem side)).map (pay cells)).sum =
      ∑ e : N.CrossingEdge cell, if (endpointCell N cell side e).val ∈ cells then N.width e.val else 0 := by
  rw [filter_pay,rect.count,range_pay]
  symm
  apply Fintype.sum_of_injective (Packing.CableTriples.wireOrd N cell edgeID) (Packing.CableTriples.wireOrd N cell edgeID).injective
  · intro i outside
    rw [rect.unused side i outside]
    rfl
  · intro e
    change _ = optPay cells (cable l mem side (edgeID e.val).val)
    rw [rect.crossing]
    by_cases pos : 0<N.width e.val
    · simp only [ite_eq_left pos,optPay,pay,actualQuad]
    · simp [Nat.eq_zero_of_not_pos pos,optPay]

private theorem live_charge (cells : Finset ℕ) (rows : List Row) (supplied base : ℕ → ℕ) :
    ((rows.filterMap (live supplied base)).map (pay cells)).sum ≤
      (rows.map (fun r => if r.cell∈cells then r.width else 0)).sum := by
  rw [filter_pay]
  apply List.sum_le_sum
  intro r _
  unfold live
  split <;> simp [optPay,pay]

include rect in
/-- A single real cell receives only its true crossing cable ends and the occupied
intervals among the rows delivered to that cell. -/
theorem cell_active_le (c : Fin C) (supplied : ℕ → ℕ) (rows : List Row) (data : ℕ → ℕ → Bool) :
    activeWidth (spans (stream l mem supplied rows) data c.val) ≤
      (∑ e : N.CrossingEdge cell, if endpointCell N cell false e=c then N.width e.val else 0)+
      (∑ e : N.CrossingEdge cell, if endpointCell N cell true e=c then N.width e.val else 0)+
      (rows.map (fun r => if r.cell=c.val then r.width else 0)).sum := by
  have sum := count_selected {c.val} (stream l mem supplied rows) data
  simp only [Finset.sum_singleton] at sum
  rw [sum]
  simp only [stream,List.map_append,List.sum_append]
  rw [cable_charge N cell edgeID portID l mem rect {c.val} false,cable_charge N cell edgeID portID l mem rect {c.val} true]
  simp only [Finset.mem_singleton,Fin.val_inj]
  apply Nat.add_le_add_left
  simpa only [Finset.mem_singleton] using live_charge {c.val} rows supplied (fun i => mem (l.cells+2*i+1))

/-- Directly sum the actual three-pass source stream over the assigned host cells.
The private metadata rows need not occupy one interval per original site. -/
theorem active_load {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
    {dim blocks b K h m' : ℕ} {D : LengthDeclaration dim g.groups} {label : Fin g.cells → Label (dim+1) g.groups}
    {A : Type*} [Fintype A] {recv : A → Fin g.cells} {incoming : A → ℕ}
    {bits : P → ℕ} (N : Network z P bits) (cell : N.Site → Fin g.cells)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (ord : N.CrossingEdge cell ≃ Fin m')
    (l : HostScatter.Layout) (mem supplied : ℕ → ℕ) (rows : List Row) (data : ℕ → ℕ → Bool)
    (rect : CableRows N cell edgeID portID l mem)
    (installed : RowLocations rows (Fin.val : Fin g.cells → ℕ) recv incoming)
    (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming) (team : Fin (teams.r+1)) (X : ℕ)
    (pass : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256)
    (cap : ∀ pair, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) pair ≤ blocks*(h*b)) :
    let who := fun c : Fin g.cells => assigned (teams.owners+(label c D.1).val)
    assignedSum who team.val (fun c => activeWidth (spans (stream l mem supplied rows) data c.val)) ≤
      2*(1000000*X/256)+X := by
  intro who
  let selected := Finset.univ.filter (fun c : Fin g.cells => who c=team.val)
  let numeric := selected.image Fin.val
  have select (c : Fin g.cells) : c.val∈numeric ↔ who c=team.val := by
    change c.val ∈ selected.image Fin.val ↔ _
    constructor
    · intro h; obtain ⟨a,ha,e⟩ := Finset.mem_image.mp h
      exact Fin.ext e ▸ (Finset.mem_filter.mp ha).2
    · intro h; exact Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ c,h⟩,rfl⟩
  rw [TypedBatch.assigned_eq_sum]
  change (∑ c ∈ selected, activeWidth (spans (stream l mem supplied rows) data c.val)) ≤ _
  have imageSum : (∑ c ∈ numeric, activeWidth (spans (stream l mem supplied rows) data c)) =
      ∑ c ∈ selected, activeWidth (spans (stream l mem supplied rows) data c.val) :=
    Finset.sum_image (fun _ _ _ _ e => Fin.ext e)
  rw [←imageSum,count_selected]
  simp only [stream,List.map_append,List.sum_append]
  change ((((List.range l.count).filterMap (cable l mem false)).map (pay numeric)).sum +
    (((List.range l.count).filterMap (cable l mem true)).map (pay numeric)).sum) +
    ((rows.filterMap (live supplied fun c => mem (l.cells+2*c+1))).map (pay numeric)).sum ≤ _
  rw [cable_charge N cell edgeID portID l mem rect numeric false,cable_charge N cell edgeID portID l mem rect numeric true]
  simp_rw [select]
  let owner := fun u : Fin g.groups => assigned (teams.owners+u.val)
  have inc := incidence (blocks*(h*b)) D.1 (cablePair ord (crossSrc N cell) (crossDst N cell) label)
    (crossWidth N cell ∘ ord.symm) owner team.val cap
  have re (side : Bool) : (∑ e : N.CrossingEdge cell, if who (endpointCell N cell side e)=team.val then N.width e.val else 0) =
      ∑ i : Fin m', if who (endpointCell N cell side (ord.symm i))=team.val then N.width (ord.symm i).val else 0 :=
    (ord.symm.sum_comp _).symm
  rw [re false,re true]
  have ⟨del,raw⟩ := assigned_input_bounds schedule image team X pass
  apply Nat.add_le_add (inc.trans (Nat.mul_le_mul_left 2 raw))
  apply (live_charge numeric rows supplied _).trans
  have mapped := assignedSum_subitems installed.ordinal (fun i => recv (installed.ordinal i)) recv who team.val
    (fun i => (rows.get i).width) incoming (fun _ => rfl) (fun i => (installed.span i).ge)
  apply le_trans _ (mapped.trans del)
  conv_lhs => rw [←List.ofFn_get rows,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_le_sum
  intro i _
  have cellEq := installed.cell i
  change (recv (installed.ordinal i)).val=(rows.get i).cell at cellEq
  simp only [Function.comp_apply]
  rw [←cellEq]
  simp only [select,le_refl]

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFragmentSourceWords

/-! # Reading the actual sparse source operands in the receiving team's memory

The physical directory uses one absolute source pointer per interval. Crossing
bits at that pointer must be the selected end of the routed assignment; the
two free fields must be the actual substituted bit and programmed literal.
Each owner only reads the spans of its assigned cells.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.Directory BorderVNP.Cube Cube.Physical
open RoutingISA RoutingISA.SparseExterior VPVNP.BurstRAM
open scoped Classical

variable {D R r w link V g C m n : ℕ} (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g) (lp : ℕ → ℕ × ℕ)
    (origin stride : ℕ) (input : FreePort R r w → Bool) (ends : Bool → LiveBit N cell → Bool)

/-- Physical source-word readback at the actual owner of each cell. Only bits
present in the chronological fragment stream require a memory read. -/
structure SourceWords (mem : Fin C → ℕ → ℕ) : Prop where
  crossing : ∀ (side : Bool) (e : N.CrossingEdge cell) (j : Fin (N.width e.val)),
    let c := endpointCell N cell side e
    mem c (origin+c.val*stride+endpointRow N cell edgeID portID side e+j.val) = (ends side ⟨e,j⟩).toNat
  free : ∀ z : FreePort R r w,
    let a := freeLane hg room z
    let c := cell (N.attach a.1)
    mem c (origin+c.val*stride+(laneAddress lp a).2) = (input z).toNat

local notation "bank" => fillFree hg room input (fun _ => false)
local notation "data" => endData N cell edgeID portID bank ends

/-- Protected subsequent stores transport true source readbacks without
requiring any protected address in another team's memory. -/
theorem SourceWords.protected {before after : Fin C → ℕ → ℕ}
    (words : SourceWords N cell edgeID portID hg room lp origin stride input ends before)
    (placement : LivePlacement N cell edgeID portID lp)
    (keep : ∀ c, ∀ j < suppliedSize N cell c, after c (origin+c.val*stride+j) = before c (origin+c.val*stride+j)) :
    SourceWords N cell edgeID portID hg room lp origin stride input ends after := by
  constructor
  · intro side e j c
    let k := endpointRow N cell edgeID portID side e
    have hk : k+j.val < suppliedSize N cell c :=
      (Nat.add_lt_add_left j.isLt _).trans_le (endpointRow_fits N cell edgeID portID side e)
    have move := keep c (k+j.val) hk
    rw [←Nat.add_assoc] at move
    exact move.trans (words.crossing side e j)
  · intro z a c
    have addr := placedOrdinal N cell edgeID portID placement c ⟨a.1,rfl⟩ a.2
    have fit : (laneAddress lp a).2 < suppliedSize N cell c := by rw [addr]; exact Fin.isLt _
    exact (keep c _ fit).trans (words.free z)

variable {W entries desc : ℕ} (pp : ℕ → ℕ × ℕ) (supplied : ℕ → ℕ)
    (placement : LivePlacement N cell edgeID portID lp)
    (counts : ∀ c : Fin C, supplied c.val = suppliedSize N cell c)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    {l : HostScatter.Layout} {geo : ℕ → ℕ} (rows : CableRows N cell edgeID portID l geo)
    (bases : ∀ c : Fin C, geo (l.cells+2*c.val+1) = origin+c.val*stride)
    {actual : Fin C → Memory W}
    (words : SourceWords N cell edgeID portID hg room lp origin stride input ends (fun c => readings (actual c)))

local notation "dir" => freeDirectory R r w link V g entries desc
local notation "quads" => stream l geo supplied (Layout.directory dir pp lp)

include rows placement counts privateAfter bases words in
/-- Every physical source word in a selected cell's span list contains the
Boolean bit of that cell's canonical supplied evaluator operand. -/
theorem spans_source_reads (c : Fin C) : ∀ s ∈ spans quads data c.val, s.Reads (actual c) := by
  intro s mems
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mems
  obtain ⟨hit,own⟩ := List.mem_filter.mp mq
  have hc : q.cell = c.val := of_decide_eq_true own
  apply Quad.span_reads
  intro j
  have cross (side : Bool) (inPass : q ∈ (List.range l.count).filterMap (cable l geo side)) :
      (actual c (q.source+j.val)).val = ((data) q.cell (q.start+j.val)).toNat := by
    obtain ⟨k,hk,source⟩ := List.mem_filterMap.mp inPass
    obtain ⟨e,_,_,eq⟩ := (cable_some_iff rows (List.mem_range.mp hk) side q).mp source
    subst q
    let v := endpointCell N cell side e
    have name : v = c := Fin.ext hc
    subst c
    change readings (actual v) (geo (l.cells+2*v.val+1)+endpointRow N cell edgeID portID side e+j.val) =
      ((data) v.val (endpointRow N cell edgeID portID side e+j.val)).toNat
    rw [bases]
    exact (words.crossing side e j).trans (congrArg Bool.toNat (endData_endpoint N cell edgeID portID bank ends side e j).symm)
  rcases List.mem_append.mp hit with h | h
  · rcases List.mem_append.mp h with h | h
    · exact cross false h
    · exact cross true h
  · let base := fun c => geo (l.cells+2*c+1)
    have loc := (stream_located l geo supplied (Layout.directory dir pp lp) q (List.mem_append_right _ h)).2
    obtain ⟨z,address⟩ := (liveQuads_atBit_iff hg room pp lp supplied base privateAfter
      (live_base_fits N cell edgeID portID placement supplied counts) (q.atBit j)).mp
      ⟨q,(show q ∈ liveQuads (dir) pp lp supplied base from h),j,rfl⟩
    let a := freeLane hg room z
    let v := cell (N.attach a.1)
    have owner := congrArg Prod.fst address
    have disp := congrArg Prod.snd address
    change (lp (a.1.1.val*V+a.1.2.val)).1 = q.cell at owner
    change (laneAddress lp a).2 = q.start+j.val at disp
    have hv := congrArg Prod.fst (placement a.1)
    change (lp (a.1.1.val*V+a.1.2.val)).1 = v.val at hv
    have hcell := Fin.ext ((hv.symm.trans owner).trans hc)
    have atBit := endData_group N cell edgeID portID placement bank ends a
    rw [address] at atBit
    change (data) q.cell (q.start+j.val) = (bank) a.1 a.2 at atBit
    have bit := fillFree_read hg room input (fun _ => false) z
    change (bank) a.1 a.2 = input z at bit
    rw [atBit,bit,loc,hc,bases,Nat.add_assoc,←disp,←hcell]
    exact words.free z

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryOriginalInputs

/-! # Inputs for the original private-box directory of a packed history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Packing.Inherited FrozenTape SiteWords

/-- The two retained tape schemas and the input rows from which the packet
builder computes the directory of the original private boxes. -/
structure OriginalGeometry (entries cells : ℕ) where
  /-- Number of original site rows, including public site rows. -/
  nr : ℕ
  /-- Common upper bound on tags per tape row. -/
  cap : ℕ
  /-- Number of pin bits for each first-tape input. -/
  oldWidth : ℕ
  /-- Number of pin bits for each final binding input. -/
  tieWidth : ℕ
  /-- Type of row indices in the first tape schema. -/
  OldAT : Type
  /-- Type of input indices in the first tape schema. -/
  OldBT : Type
  /-- Type of row indices in the final binding schema. -/
  TieAT : Type
  /-- Type of input indices in the final binding schema. -/
  TieBT : Type
  /-- Arguments used by the cell-size and report columns. -/
  Scope : Type
  /-- Schema of the retained history rows. -/
  oldSchema : FrozenTape.Schema OldAT OldBT
  /-- Schema of the final binding rows. -/
  tieSchema : FrozenTape.Schema TieAT TieBT
  /-- Original site row occupied by each private transmission entry. -/
  inputEntry : Fin entries ↪ Fin nr
  /-- Public factor tables stored at the other original site rows. -/
  known : Fin nr → List (List CellSparse.Factor)
  /-- Every retained history row fits the common tag bound. -/
  oldCap : ∀ j, (oldSchema.tags j).length ≤ cap
  /-- Every final binding row fits the common tag bound. -/
  tieCap : ∀ j, (tieSchema.tags j).length ≤ cap
  /-- Source argument for the private-wire count at each cell. -/
  privateArgs : Fin (cells + 1) → Scope
  /-- Source arguments for the report digits at each cell. -/
  reportArgs : Fin (cells + 1) → List (List Scope)
  /-- Numeric value of a source argument. -/
  geometryArg : Scope → ℕ
  /-- Input assignment for the retained history rows. -/
  oldPins : Pins OldAT OldBT oldWidth → Bool
  /-- Input assignment for the final binding rows. -/
  tiePins : Pins TieAT TieBT tieWidth → Bool
  /-- Receiving cell of each original site row. -/
  originCell : Fin nr → Fin cells
  /-- Wire displacement for shifting the retained rows at each site. -/
  oldOff : Fin nr → ℕ
  /-- Box displacement for rebasing the retained rows at each site. -/
  oldBox : Fin nr → ℕ

/-- Build the packet directory, using the original transmission embedding to
distinguish a private box from a public table on each input row. -/
noncomputable def OriginalGeometry.directory {entries cells : ℕ} (g : OriginalGeometry entries cells) :
    SiteWords.Directory (Fin (roster g.nr g.oldSchema g.tieSchema).length) (Fin entries) (cells + 1) :=
  History.directory g.oldSchema g.tieSchema (originalBoxes g.inputEntry g.known) g.oldCap g.tieCap
    g.privateArgs g.reportArgs g.geometryArg g.oldPins g.tiePins g.originCell g.oldOff g.oldBox

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end
