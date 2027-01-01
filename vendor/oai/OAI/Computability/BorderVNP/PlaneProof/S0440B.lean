module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0387
public import OAI.Computability.BorderVNP.PlaneProof.S0302
public import OAI.Computability.BorderVNP.PlaneProof.S0283
public import OAI.Computability.BorderVNP.PlaneProof.S0435
public import OAI.Computability.BorderVNP.PlaneProof.S0214
public import OAI.Computability.BorderVNP.PlaneProof.S0429
public import OAI.Computability.BorderVNP.PlaneProof.S0434
public import OAI.Computability.BorderVNP.PlaneProof.S0435B
public import OAI.Computability.BorderVNP.PlaneProof.S0217
public import OAI.Computability.BorderVNP.PlaneProof.S0434B
public import OAI.Computability.BorderVNP.PlaneProof.S0428
public import OAI.Computability.BorderVNP.PlaneProof.S0408B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteCandidateSewnRows

/-! # Actual sparse row names and exterior lane reads of a finite candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch FiniteDiagonal
open Inherited
open scoped BigOperators Classical BorderVNP.Epoch.Cube

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (volume : ℕ)
    (installed : bottom.val.pack.layout = (FinitePrewire.fieldGrid G axes gridDepth order position volume).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)


/-- The rectangle of four potential exterior intervals per original team and tile. -/
noncomputable abbrev fieldSewParams : FieldExport.Params :=
  ⟨R,r,G.program.length+t,link,GridHosts.inputBlockWidth r n axes gridDepth,GridHosts.tileCount axes gridDepth⟩

local notation "params" => fieldSewParams G axes gridDepth
local notation "groups" => (fan S)^T
local notation "tiles" => GridHosts.tileCount axes gridDepth
local notation "block" => GridHosts.inputBlockWidth r n axes gridDepth
local notation "state" q => Subtype.val (ProfileSum.term (packHistory bottom (Machine.epoch M) T) q)
local notation "network" q => Pack.layout (flattenPack T (EnrichedOuter.State.pack (state q)))
local notation "sewn" q => fieldSewnLayout G axes gridDepth order position count M bottom volume installed q
local notation "hosts" q => fieldBlockHosts G axes gridDepth order position count M bottom volume installed q

/-- The physical retained sites keep their names, the old cables keep their
stored IDs, and the new cables occupy exactly their live four-slot ordinals. -/
noncomputable def fieldSewnRows (hp : (params).Valid) (q : (packHistory bottom M.epoch T).Index) :
    Rows ⟨(shape T).sites,(shape T).edges+(params).slots⟩ (sewn q) :=
  ⟨(state q).rows.site,FieldExport.mergedEdges params hp (state q).rows.edge⟩

/-- Read an old local incidence lane by its exact source ordinal after
sewing. A vacant old grid lane has no source and reads zero. -/
noncomputable def fieldSewnRead (hp : (params).Valid) (q : (packHistory bottom M.epoch T).Index) (v : (network q).Site) :
    Fin (incoming (network q) v) → Option (Fin (incoming (sewn q) v)) :=
  let h := hosts q
  let room := GridHosts.gridRoom G (show 0 < tiles from Fintype.card_pos)
  let lane := GridHosts.groupedLane G tiles Fintype.card_pos groups copies count
  SewnField.sewnRead (network q) lane h.bundle (fun _ : FreeBlock R tiles => block) (freeLane hp.block room)
    h.groupOwner (h.groupAligned hp.block room) (state q).rows.edge (SelectedSchedule.fieldIncomingPorts S tiles T)
    (fieldSewnRows G axes gridDepth order position count M bottom volume installed hp q).edge finProdFinEquiv.toEmbedding v

/-- The restored old local word and the actual sewn scalar table use the
same sources at each site. All slots are interpreted in their true physical
directories, including loops, unoccupied old lanes and padded intervals. -/
theorem fieldSewnRead_table (hp : (params).Valid) (q : (packHistory bottom M.epoch T).Index) (v : (network q).Site)
    (z : ∀ a : Incident (sewn q) v, Fin ((sewn q).width a.val) → Bool)
    (x : ∀ _ : Attached (sewn q) v, Fin block → Bool) :
    let rows := fieldSewnRows G axes gridDepth order position count M bottom volume installed hp q
    let read := fieldSewnRead G axes gridDepth order position count M bottom volume installed hp q v
    ∃ (oldZ : ∀ a : Incident (network q) v, Fin ((network q).width a.val) → Bool)
      (oldX : ∀ _ : Attached (network q) v, Fin (copies*block) → Bool),
      (∀ k, (read k).elim false (inputWords (sewn q) rows.edge finProdFinEquiv.toEmbedding v z x) =
        inputWords (network q) (state q).rows.edge (SelectedSchedule.fieldIncomingPorts S tiles T) v oldZ oldX k) ∧
      sewnFieldTable G axes gridDepth order position count M bottom volume installed hp.block q v z x =
        (flattenPack T (state q).pack).table v oldZ oldX := by
  let h := hosts q
  let room := GridHosts.gridRoom G (show 0 < tiles from Fintype.card_pos)
  let lane := GridHosts.groupedLane G tiles Fintype.card_pos groups copies count
  let rows := fieldSewnRows G axes gridDepth order position count M bottom volume installed hp q
  have same := SewnField.sewnRead_table (network q) lane h.bundle (fun _ : FreeBlock R tiles => block)
    (freeLane hp.block room) h.groupOwner (h.groupAligned hp.block room) (state q).rows.edge
    (SelectedSchedule.fieldIncomingPorts S tiles T) rows.edge finProdFinEquiv.toEmbedding (flattenPack T (state q).pack).table v z x
  exact ⟨_,_,same⟩

/-- Reinterpreting the finite candidate's real input lanes and partner
intervals preserves each scalar occurrence bound at its original vertex. -/
theorem fieldSewn_payloadBound {Owner Param Gadget : Type} [Fintype Owner] [Fintype Param] {exp : ℕ}
    (q : (packHistory bottom M.epoch T).Index) (hg : 0 < block)
    (tag : Tracked Owner Param Gadget exp (network q)) (payload : (network q).Site → ℕ)
    (old : PayloadBound tag.tags payload) :
    let lane := GridHosts.groupedLane G tiles Fintype.card_pos groups copies count
    PayloadBound ((hosts q).grouped hg (GridHosts.gridRoom G Fintype.card_pos)
      (FineView.tracked (network q) lane tag)).tags payload :=
  fun v _ _ g => old v _ _ g

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputs

/-! # The native owned-cell scanner on its allocated physical inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open DiagonalTallyAllocation RoutingISA

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

/-- Opaque site strings live after the supplied and report words in their own
fixed-stride receive bank, at the address named by their genuine six-word row. -/
def SiteIntervals {l : ReportLayout} (cs : List (ReportCell l)) (description stride : ℕ) :=
  ∀ c ∈ cs, ∀ b ∈ c.bundles, c.external+c.supplied+c.tailWidth ≤ b.header.siteSlot ∧
    b.header.siteSlot+description ≤ c.external+stride

private theorem number_inj (h : ReportAllocation pre post banks l cs q)
    {c d : ReportCell l} (hc : c∈cs) (hd : d∈cs) (eqn : c.number=d.number) : c=d := by
  obtain ⟨ix,num⟩ := h.owned
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hd
  have e := ix.injective (Fin.ext ((num ⟨i,hi⟩).symm.trans (eqn.trans (num ⟨j,hj⟩))))
  have ij : i=j := congrArg Fin.val e
  subst j
  rfl

private theorem bank_past_le (h : ReportAllocation pre post banks l cs q) {c : ReportCell l}
    (hc : c∈cs) : c.external+banks.stride ≤ pre.start := by
  have n : c.number < banks.cells := h.bankNumber c hc
  have upper := Nat.mul_le_mul_right banks.stride n
  rw [Nat.succ_mul] at upper
  have before := h.bankBefore
  rw [(h.receiving c hc).1,CellBanks.Layout.bank]
  omega

private theorem guess_apart_site (h : ReportAllocation pre post banks l cs q) {description : ℕ}
    (site : SiteIntervals cs description banks.stride)
    {c d : ReportCell l} (hc : c∈cs) (hd : d∈cs) {b : ReportBundle} (hb : b∈c.bundles) :
    d.external+d.supplied+d.tailWidth ≤ b.header.siteSlot ∨
    b.header.siteSlot+description ≤ d.external+d.supplied := by
  obtain ⟨afterTail,within⟩ := site c hc b hb
  obtain ⟨dcap,droom⟩ := h.receiving d hd
  have cbase := (h.receiving c hc).1
  rcases lt_trichotomy c.number d.number with lt|same|gt
  · have bound := Nat.mul_le_mul_right banks.stride lt
    rw [Nat.succ_mul] at bound
    simp only [cbase,dcap,CellBanks.Layout.bank] at *
    omega
  · exact (number_inj h hc hd same) ▸ Or.inl afterTail
  · have bound := Nat.mul_le_mul_right banks.stride gt
    rw [Nat.succ_mul] at bound
    simp only [cbase,dcap,CellBanks.Layout.bank] at *
    omega

private def inputAddresses {l : ReportLayout} (cs : List (ReportCell l)) (banks : CellBanks.Layout)
    (pre : BeforeTasks) (description a : ℕ) : Prop :=
  a < banks.bankStart ∨ (pre.six ≤ a ∧ a < pre.limit) ∨
    ∃ c∈cs, ∃ b∈c.bundles, b.header.siteSlot ≤ a ∧ a < b.header.siteSlot+description

private theorem partitions (h : ReportAllocation pre post banks l cs q) :
    banks.bankStart ≤ pre.start ∧ pre.start ≤ pre.supplement ∧ pre.supplement ≤ pre.counters ∧
      pre.counters+2*pre.bound.cells ≤ pre.six ∧ pre.six+6*pre.bound.cells ≤ pre.bundleTable ∧
      pre.bundleTable+6*pre.bound.bundles ≤ pre.limit ∧ pre.limit ≤ post.start ∧
      post.start ≤ post.packed ∧ post.packed < post.refs ∧ post.refs < post.descriptors ∧ post.descriptors < post.fresh := by
  have bb := h.bankBefore
  have ab := h.preBefore
  simp only [BeforeTasks.supplement,BeforeTasks.tailWidths,BeforeTasks.counters,BeforeTasks.six,BeforeTasks.four,
    BeforeTasks.merged,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.limit,AfterTasks.packed,AfterTasks.ids,
    AfterTasks.lookupRefs,AfterTasks.lookupRows,AfterTasks.refs,AfterTasks.descriptors,AfterTasks.fresh] at ab ⊢
  omega

/-- Every original control, owned and grouped header, and delivered site remains readable
through every prefix of the chronological writes, including writes to another cell's bank. -/
private theorem readsClear (h : ReportAllocation pre post banks l cs q) {description : ℕ}
    (site : SiteIntervals cs description banks.stride) :
    ReportReadsClear (inputAddresses cs banks pre description) (cellWrites cs q) := by
  intro a ha s hs
  have parts := partitions h
  have aBound : a<pre.limit := by
    rcases ha with small|interval|⟨c,hc,b,hb,_,hi⟩
    · omega
    · exact interval.2
    · have within := (site c hc b hb).2
      have bound := bank_past_le h hc
      omega
  rcases cellWrites_range cs q s hs with stream|⟨d,hd,cell⟩
  · simp only [cursorRange,ReportWrite.within,h.initial] at stream
    omega
  · have db := h.banksOrdered d hd
    have dn := h.number_lt d hd
    have dx := (h.receiving d hd).1
    simp only [ReportCell.banksOrdered,h.widths,BeforeTasks.tailWidths,h.supplement,h.stride,h.counters] at db
    simp only [cellRange,ReportWrite.within,h.widths,BeforeTasks.tailWidths,h.supplement,h.stride,h.counters] at cell
    have dxLow : banks.bankStart ≤ d.external := by rw [dx,CellBanks.Layout.bank]; omega
    rcases ha with small|interval|⟨c,hc,b,hb,lo,hi⟩
    · omega
    · omega
    · have bEnd := (site c hc b hb).2.trans (bank_past_le h hc)
      have apart := guess_apart_site h site hc hd hb
      omega

private theorem prior_le_descriptor {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (hq : 5*q.prior ≤ q.descriptors) :
    let e := cs.foldl (fun a c => c.after a) q
    5*e.prior ≤ e.descriptors := by
  induction cs generalizing q with
  | nil => exact hq
  | cons c cs ih =>
    apply ih (c.after q)
    rw [c.after_prior,(cell_after_fields c q).2.2]
    simp only [ReportCell.operands,List.length_append,List.length_ofFn,bundleOperands_length,ReportCell.countFrame]
    omega

/-- Physical preconditions for every native iteration, starting with the actual initial
cursors of the pre- and post-task allocations. All memory hypotheses are on the original
memory, before the first scanner instruction. -/
theorem ReportAllocation.cellInputs (h : ReportAllocation pre post banks l cs q) (w description : ℕ)
    (m : ℕ → ℕ) (controls : l.ScannerControls m)
    (headers : CellPacket.WordsAt m l.headers (cs.flatMap ReportCell.headerWords))
    (received : ∀ c ∈ cs, c.Received w description m)
    (site : SiteIntervals cs description banks.stride) (controlBefore : l.control+28 ≤ banks.bankStart)
    (range : ∀ c ∈ cs, c.first+c.bundles.length ≤ pre.bound.bundles)
    (privateEnd : ∀ c ∈ cs, c.privateWires+c.supplied+c.tailWidth<2^w)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets<2^w) (room : post.fresh<2^w) :
    cellInputs w description cs q l.headers m := by
  have parts := partitions h
  have n := h.owned_le
  have heads : l.headers+6*cs.length ≤ pre.limit := by rw [h.headers]; omega
  have ep := h.ends
  have prior := prior_le_descriptor cs q (by simp [h.initial])
  refine cellInputs_of_received cs q w description l.headers m m (inputAddresses cs banks pre description)
      (fun _ _ => rfl) (readsClear h site) headers ?_ received ?_ controls ?_
      (by omega) (by rw [h.counters]; omega) width coords (by omega) ?_ ?_
  · intro i hi
    exact Or.inr (.inl ⟨by rw [h.headers]; omega,by omega⟩)
  · intro c hc
    constructor
    · intro i hi
      have bound := range c hc
      rw [h.table]
      exact Or.inr (.inl ⟨by omega,by omega⟩)
    · intro b hb j
      exact Or.inr (.inr ⟨c,hc,b,hb,by omega,by have := j.isLt; omega⟩)
  · intro j hj
    exact Or.inl (by omega)
  · intro c hc
    have g := h.banksOrdered c hc
    simp only [ReportCell.banksOrdered] at g
    have lim := range c hc
    have raw (b : ReportBundle) (hb : b∈c.bundles) :=
      (site c hc b hb).2.trans (bank_past_le h hc)
    have pq : q.packed=post.packed := h.initial ▸ rfl
    have w0 : l.tailWidths=pre.start := h.widths
    refine ⟨by rw [h.table]; omega,by omega,privateEnd c hc,by omega,by omega,?_,fun b hb => ?_⟩
    · rw [h.widths]
      have num := h.number_lt c hc
      change pre.start+c.number < 2^w
      have same : pre.supplement=pre.start+pre.bound.cells := rfl
      omega
    · exact (raw b hb).trans (by omega)
  · obtain ⟨p,r,d⟩ := ep
    refine ⟨?_,?_,d.trans room,?_⟩
    · exact h.initial ▸ p
    · exact h.initial ▸ r
    · omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowGroupCheckedFrame

/-! # Constructing the actual frame for the seventh public scheduling instruction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally CubeHeaderInstall
open TeamContraction.JointHeader Finset

/-- The computed histogram, greedy team assignment and capacity guard all start
from the physical header and the fixed arena. The word bounds concern the real
aggregate histogram and exterior volume. -/
theorem checkedFrame_of_decoded {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    (bits : List Bool) (selected m : Memory w) (regs : Bank w)
    (decl : Broadcast a.n a.header.d a.header.cap) (r X : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits selected)
    (decoded : DecodedRows a (readings pub) f.dst decl (readings selected) (.ofWords regs m))
    (axis : readCode (a.n+1) decl.1 < a.n+1) (axes : a.header.a = a.n+1)
    (primary : (pub 0).val+112 ≤ a.header.header) (extent : f.dst+bits.length ≤ a.header.header)
    (count : readings selected ((pub 0).val+11) = a.cells)
    (teams : f.teams = r+1) (reserved : a.teams = r+1) (budget : (old 0).val = X)
    (alpha : 0 < a.header.d) (high : a.stop < 2^w) (million : 1000000 < 2^w)
    (scaled : 1000000*X*(r+1) < 2^w) :
    let frame := (pub 0).val
    let l := weightLayout a frame (readCode (a.n+1) decl.1)
    (∑ i ∈ range a.header.d, l.weight (readings m) i) < 2^w →
      GroupWeights.CheckedFrame l (teamLayout a r) (readings m) w X := by
  intro frame l mass
  obtain ⟨hist,assign,guard⟩ := groupFields_of_decoded pub f a old fresh profile gates outputs width off ell
    bits selected m regs decl r X pins decoded axis primary extent count teams budget high
  have fit := weightFits_of_arena a w frame _ (readings m) axes alpha axis high mass
  have room := weightSetup_of_arena a w frame _ (readings m) primary axis high million fit
  have cap := budgetFits_of_arena a w frame r X reserved primary high million scaled
  have frameBound : frame+77 < 2^w := by
    have header := header_le_publicBase a
    have before := a.separated
    dsimp only [frame] at *
    omega
  refine ⟨hist,room,fit,teamAllocated_of_arena a w r reserved high,frameBound,assign,rfl,rfl,?_,guard,cap,?_⟩
  · intro k hk i _
    simp at hk
    exact (groupFrame_ne a frame primary k (by omega)).1 i
  · intro k hk
    simp at hk
    obtain ⟨one,two,three⟩ := groupFrame_ne a frame primary k (by omega)
    exact ⟨fun i _ => one i,fun j => two j.val,fun i _ => three i⟩

/-- From the actual return of the label and interval passes, execute the fitted powers
and declaration programs and recover the checked scheduling frame on their exact image.
The declaration needs only its intrinsic binary range checks here. -/
theorem checkedFrame_of_pins {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (selected : Memory w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap)
    (r X : ℕ) :
    let frame := (pub 0).val
    let l := weightLayout a frame (readCode (a.n+1) decl.1)
    let input := powerHeaderImage a f.dst (readings selected)
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    BootPins pub f (jointFields (a.extension old) fresh G.length gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw selected → a.header = physical →
    frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header → readings selected (frame+11) = a.cells →
    f.teams = r+1 → a.teams = r+1 → (old 0).val = X → 0 < a.header.d → 0 < a.header.blocks →
    0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w → 1000000 < 2^w → 1000000*X*(r+1) < 2^w →
    declarationInRange decl → (∑ i ∈ range a.header.d, l.weight input i) < 2^w →
    GroupWeights.CheckedFrame l (teamLayout a r) input w X := by
  intro frame l input raw physical pins eq primary extent count teams reserved budget alpha blocks stride high million scaled valid mass
  have check := publicBoot_pinned a old fresh gates outputs width off ell mac reg G claims pad decl
    pins eq primary extent alpha blocks stride high
  obtain ⟨_,out,m,_,_,decoded⟩ := check.complete valid
  have image : readings m = input := decoded.1
  rw [← image] at mass ⊢
  exact checkedFrame_of_decoded pub f a old fresh G.length gates outputs width off ell raw selected m out decl
    r X pins decoded valid.1 (congrArg Inputs.a eq) primary extent count teams reserved budget alpha high million scaled mass

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedGroupImage

/-! # Physical load image from the chosen native labels and the actual decoded row table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open GroupWeights CubeHeaderInstall TeamContraction.JointHeader

/-- The packed label table and incoming demand array precede the powers.
The power and header writes consequently retain both chooser outputs. -/
theorem arena_label_arrays (a : CubeArena.Layout) : a.header.packetBase ≤ a.publicBase ∧
    a.publicBase+a.cells ≤ a.powerBase ∧ a.publicBase ≤ a.demands ∧
    a.demands+a.cells ≤ a.widthBase ∧ a.widthBase ≤ a.powerBase := by
  have s := a.separated
  have e : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right _ _
  simp only [CubeArena.Layout.powerBase,CubeArena.Layout.ordinalBase,CubeArena.Layout.widthBase,
    CubeArena.Layout.dataMean,CubeArena.Layout.cableMean,CubeArena.Layout.demands,CubeArena.Layout.nodes,
    CubeArena.Layout.heads,CubeArena.Layout.publicBase,CubeArena.Layout.vertexBase,CubeArena.Layout.singleBank] at *
  omega

/-- The addressed winning cell codes and incoming widths in the seven-stage
prefix input equal the actual native chooser's mathematical outputs. -/
theorem directoryImage_pinned {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (f : BroadcastFrame) (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    {bits : List Bool} (r : Bank w) (m : Memory w) {es mid selected}
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits m)
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) r m es mid selected)
    (fitted : LabelPrefixFits (pub 0).val w (readings m)) (endRoom : a.stop < 2^w) (labelFit : a.alphabet < 2^w)
    (cells : readings m ((pub 0).val+11) = a.cells) :
    let dir := LabelIndex.layout (pub 0).val (readings m)
    let input := powerHeaderImage a f.dst (readings selected)
    a.cells = dir.cells ∧ a.demands = dir.data ∧
      DirectoryWords dir (readings m) fitted.endpoints (a.alphabet-1) a.publicBase input := by
  intro dir input
  have ar := arena_label_arrays a
  have pe := (arenaExtents a).2.2
  have lim : a.powerBase < 2^w := by omega
  have p48 := pins.arenaOperand a old fresh profile gates outputs width off ell (k := 48) rfl (by omega : a.publicBase < 2^w)
  have p51 := pins.arenaOperand a old fresh profile gates outputs width off ell (k := 51) rfl (by omega : a.demands < 2^w)
  have p56 := pins.arenaOperand a old fresh profile gates outputs width off ell (k := 56) rfl labelFit
  have p57 := pins.arenaOperand a old fresh profile gates outputs width off ell (k := 57) rfl (by omega : a.widthBase < 2^w)
  have ed : dir.data = a.demands := p51
  have ec : dir.cells = a.cells := cells
  have ez : dir.labels = a.alphabet := p56
  change readings m ((pub 0).val+48) = a.publicBase at p48
  change readings m ((pub 0).val+57) = a.widthBase at p57
  have fromLabel := labelDirectoryWords_of_run pub mac r m run fitted (by change dir.data+dir.cells ≤ _; rw [ed,ec,p57]; exact ar.2.2.2.1)
  change DirectoryWords dir (readings m) fitted.endpoints (dir.labels-1) (readings m ((pub 0).val+48)) (readings selected) at fromLabel
  rw [ez,p48] at fromLabel
  have keep (x : ℕ) (after : a.publicBase ≤ x) (before : x < a.powerBase) : input x = readings selected x := by
    change headerImage a.header a.n _ _ (CubePowers.image a.header.d a.powerBase (a.n+1) (readings selected)) x = _
    rw [headerImage_outside _ _ _ _ _ _ (.inr (ar.1.trans after))]
    simp [CubePowers.image,show ¬ a.powerBase ≤ x by omega]
  refine ⟨ec.symm,ed.symm,fromLabel.congr (fun j => ?_) (fun j => ?_)⟩
  · have hj := j.isLt
    exact keep _ (by omega) (by omega)
  · have hj := j.isLt
    exact keep _ (by omega) (by omega)

/-- Real public label and interval execution and genuine native declaration
decoding furnish the complete histogram input image for the actual cells and
every seven-word delivery. -/
theorem groupImage_pinned {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (f : BroadcastFrame) (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    {bits : List Bool} (r : Bank w) (m : Memory w) {es mid selected}
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits m)
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) r m es mid selected)
    (fitted : LabelPrefixFits (pub 0).val w (readings m)) (endRoom : a.stop < 2^w) (labelFit : a.alphabet < 2^w)
    (cells : readings m ((pub 0).val+11) = a.cells) (positive : 0 < a.header.d) (i : Fin (a.n+1))
    (decl : Broadcast a.n a.header.d a.header.cap) (z : NatState)
    (decoded : DecodedRows a (readings pub) f.dst decl (readings selected) z) :
    let dir := LabelIndex.layout (pub 0).val (readings m)
    let wl := weightLayout a (pub 0).val i.val
    let D : LengthDeclaration a.n a.header.d := (i,fun p j => readCode (a.header.cap+1) (decl.2 p j))
    let label := directoryLabel (l := wl) (dir := dir) (before := readings m) cells.symm positive fitted.endpoints a.n
    let recv := directoryRecv (l := wl) (dir := dir) (before := readings m) cells.symm fitted.endpoints
    let widthAt := fun j : Fin dir.deliveryCount => (LabelIndex.deliveryAt dir (readings m) j.val).2
    PhysicalImage wl (powerHeaderImage a f.dst (readings selected)) a.header.blocks a.b a.K a.h D label recv widthAt := by
  intro dir wl D label recv widthAt
  obtain ⟨ec,ed,words⟩ := directoryImage_pinned pub mac f a old fresh profile gates outputs width off ell r m pins run fitted
    endRoom labelFit cells
  have stored : CubeLengths.StoredRows (powerHeaderImage a f.dst (readings selected)) wl.rows D.2 :=
    decoded.1 ▸ decoded.2.2.2.2.2.1
  apply DirectoryWords.toPhysicalImage (l := wl) (dir := dir) (before := readings m) (ep := fitted.endpoints) (n := a.n) (blocks := a.header.blocks) (b := a.b) (K := a.K) (h := a.h) D positive ec ed words rfl rfl stored
  · exact a.rowSelectorBits_eq
  · rfl
  · rfl
  · rfl

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowGroupRawRoom

/-! # Histogram bounds before the physical row checks

Every ordered symbol pair can charge at most one group, and every delivery
charges exactly one group. These facts give a uniform upper bound for all
in-range declaration streams, including those rejected by the later row checks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Finset

private theorem rowCharge_sum_le (l : Layout) (mem : ℕ → ℕ) (cap q : ℕ)
    (positive : 0 < l.groups) (hq : q < l.groups*l.groups)
    (row : ∀ s < l.groups, ∀ t < l.groups, mem (l.rowAddr s t) ≤ cap) :
    ∑ s ∈ range l.groups, l.rowCharge mem q s ≤ cap+l.selectors := by
  have hs := (Nat.div_lt_iff_lt_mul positive).mpr hq
  have ht := Nat.mod_lt q positive
  rw [sum_eq_single_of_mem (q/l.groups) (mem_range.mpr hs)]
  · unfold Layout.rowCharge
    split
    · exact Nat.add_le_add_right (row _ hs _ ht) _
    · exact Nat.zero_le _
  · intro s _ diff
    simp [Layout.rowCharge,Ne.symm diff]

private theorem dataCharge_sum (l : Layout) (mem : ℕ → ℕ) (c : ℕ) (positive : 0 < l.groups) :
    ∑ s ∈ range l.groups, l.dataCharge mem c s = mem (l.demands+c) := by
  have pos : l.symbol mem c < l.groups := Nat.mod_lt _ positive
  rw [sum_eq_single_of_mem (l.symbol mem c) (mem_range.mpr pos)]
  · simp [Layout.dataCharge]
  · intro s _ diff
    simp [Layout.dataCharge,Ne.symm diff]

/-- A legal but incorrect declaration can change each incident row word by at
most the cap. It cannot duplicate a cell's incoming demand across groups. -/
theorem histogram_mass_le (l : Layout) (mem : ℕ → ℕ) (cap : ℕ)
    (positive : 0 < l.groups) (row : ∀ s < l.groups, ∀ t < l.groups, mem (l.rowAddr s t) ≤ cap) :
    ∑ s ∈ range l.groups, l.weight mem s ≤
      1000000*(l.groups*l.groups*(cap+l.selectors) + ∑ c ∈ range l.cells, mem (l.demands+c)) + l.groups*l.raw := by
  have shared : ∑ s ∈ range l.groups, l.sharedTotal mem (l.groups*l.groups) s ≤
      l.groups*l.groups*(cap+l.selectors) := by
    unfold Layout.sharedTotal
    rw [sum_comm]
    simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_id] using
      (sum_le_sum (fun q hq => rowCharge_sum_le l mem cap q positive (mem_range.mp hq) row))
  have data : ∑ s ∈ range l.groups, l.dataTotal mem l.cells s = ∑ c ∈ range l.cells, mem (l.demands+c) := by
    unfold Layout.dataTotal
    rw [sum_comm]
    exact sum_congr rfl (fun c _ => dataCharge_sum l mem c positive)
  simp only [Layout.weight,TeamNative.scaledWeight,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_id,data]
  omega

end Cube.GroupWeights

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Physical Finset

/-- The actual accepted bit decoder places in-range row values at the exact
addresses used by the histogram's sorted-pair reads. -/
theorem histogramRow_le (a : CubeArena.Layout) (pub : Arg → ℕ) (saved frame axis : ℕ)
    (decl : Broadcast a.n a.header.d a.header.cap) (before : ℕ → ℕ) (z : NatState)
    (decoded : DecodedRows a pub saved decl before z) (rangeOk : declarationInRange decl)
    (valid : axis < a.n+1) (s : ℕ) (hs : s < a.header.d) (t : ℕ) (ht : t < a.header.d) :
    z.mem ((weightLayout a frame axis).rowAddr s t) ≤ a.header.cap := by
  let i : Fin (a.n+1) := ⟨axis,valid⟩
  let u : Fin a.header.d := ⟨min s t,(min_le_left s t).trans_lt hs⟩
  let v : Fin a.header.d := ⟨max s t,max_lt hs ht⟩
  have order : u ≤ v := (min_le_left s t).trans (le_max_left s t)
  have rows := decoded.2.2.2.2.2.1 u v i
  rw [CubeLengths.entryOrder_val,ite_eq_left order] at rows
  have word := rangeOk.2 (Sym2.mk u v) i
  have eq : z.mem ((weightLayout a frame axis).rowAddr s t) = readCode (a.header.cap+1) (decl.2 (Sym2.mk u v) i) := by
    simpa only [weightLayout,GroupWeights.Layout.rowAddr,CubeHeaderInstall.Inputs.decoder,u,v,i,Nat.add_assoc] using rows
  omega

/-- The reserved pair views dominate every in-range row and selector word.
The two raw endpoints of an ordered wire contribute to at most two groups.
Consequently the full histogram fits a fixed multiple of the actual allocation
plus its incoming demand, independent of the correctness of the claimed lengths. -/
theorem rawHistogram_le (a : CubeArena.Layout) (pub : Arg → ℕ) (saved frame axis : ℕ)
    (decl : Broadcast a.n a.header.d a.header.cap) (before : ℕ → ℕ) (z : NatState)
    (decoded : DecodedRows a pub saved decl before z) (rangeOk : declarationInRange decl)
    (valid : axis < a.n+1) (positive : 0 < a.header.d) :
    ∑ s ∈ range a.header.d, (weightLayout a frame axis).weight z.mem s ≤
      1000000*(a.stop+∑ c ∈ range a.cells, z.mem (a.demands+c)) + 2*a.stop := by
  let l := weightLayout a frame axis
  have sum := GroupWeights.histogram_mass_le l z.mem a.header.cap positive
    (histogramRow_le a pub saved frame axis decl before z decoded rangeOk valid)
  have ⟨_,_,vertex,publicLe,views,endCell⟩ := a.separated
  have stride : a.header.cap+l.selectors ≤ a.pairStride := by
    unfold CubeArena.Layout.pairStride
    dsimp only [l,weightLayout]
    omega
  have shared := Nat.mul_le_mul_left (a.header.d*a.header.d) stride
  rw [pow_two] at views
  have bound : a.header.d*a.header.d*(a.header.cap+l.selectors) ≤ a.stop := by omega
  let bc := a.header.blocks*(a.h*a.b)
  let q := a.alphabet/a.header.d
  have first : a.header.d*q ≤ a.alphabet := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self ..
  have raw : a.header.d*l.raw ≤ 2*a.stop := calc
    _ = bc*((a.header.d*q)*(2*a.alphabet-q)) := by
      dsimp only [l,weightLayout,GroupWeights.Layout.raw,bc,q]
      ring
    _ ≤ bc*(a.alphabet*(2*a.alphabet)) :=
      Nat.mul_le_mul_left bc (Nat.mul_le_mul first (Nat.sub_le ..))
    _ = 2*(a.alphabet^2*bc) := by ring
    _ ≤ 2*a.stop := by
      have reserve : a.alphabet^2*bc ≤ a.vertexBase := Nat.le_add_left ..
      exact Nat.mul_le_mul_left 2 (by omega)
  change _ ≤ 1000000*(a.header.d*a.header.d*(a.header.cap+l.selectors)+
    ∑ c ∈ range a.cells, z.mem (a.demands+c)) + a.header.d*l.raw at sum
  exact sum.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right bound _)) raw)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end
