module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0380
public import OAI.Computability.BorderVNP.PlaneProof.S0378
public import OAI.Computability.BorderVNP.PlaneProof.S0302
public import OAI.Computability.BorderVNP.PlaneProof.S0274
public import OAI.Computability.BorderVNP.PlaneProof.S0284
public import OAI.Computability.BorderVNP.PlaneProof.S0372
public import OAI.Computability.BorderVNP.PlaneProof.S0379
public import OAI.Computability.BorderVNP.PlaneProof.S0194
public import OAI.Computability.BorderVNP.PlaneProof.S0232
public import OAI.Computability.BorderVNP.PlaneProof.S0262
public import OAI.Computability.BorderVNP.PlaneProof.S0357
public import OAI.Computability.BorderVNP.PlaneProof.S0375

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedOuterSignFree

/-! # Positive weights of private assignments in the attained terminal cells

All actual original, subdivision, crossing and paid private factors have
positive observation signs. The source coefficients travel as reported
field entries. The terminal private assignment therefore contributes one
exactly when the box observations, wiring records and count words agree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxRecDepth 2500
set_option maxHeartbeats 1600000

universe u

variable {D m start T : ℕ} [NeZero D] {P K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

set_option maxHeartbeats 1200000 in
/-- The actual physical subdivision and dense stored child layouts retain
positive observations at the start of each selected epoch. -/
theorem installedPrivatePrograms_signFree (h : ∀ j v, (old j v).program.SignFree) (i : Fin (fan S)) :
    ∀ v, (E.installedPrivatePrograms rows c old i v).program.SignFree := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  have hp := samePrivatePrograms_forall Site.SignFree orig (old i) (h i)
  let src : Site.Programs (P := Port S.fanIn (Port (fan S) P t) 0) a.pack.layout :=
    changePrivateInstance a.pack.layout prior
  let sub := Subdivision.subdividePrivatePrograms (P := Port S.fanIn (Port (fan S) P t) 0)
    a.pack.layout (a.routes.routes S.radius) raw.edge new.edge (rows.ports 0) src
  have hs (v) : (src v).program.SignFree := hp v
  have hz := Subdivision.subdividePrivatePrograms_signFree (P := Port S.fanIn (Port (fan S) P t) 0)
    a.pack.layout (a.routes.routes S.radius) raw.edge new.edge (rows.ports 0) src hs
  exact samePrivatePrograms_forall (P := Port S.fanIn (Port (fan S) P t) 0) Site.SignFree saved sub hz

/-- Each genuine returned histogram carries positive private observation
signs, independently of the numerical values of the paid entries. -/
theorem privatePrograms_signFree (number : e.Entry → ℕ) (h : ∀ j v, (old j v).program.SignFree)
    (q : E.F.Hist (E.run c).flat) : ∀ v, (E.privatePrograms rows c old number q v).program.SignFree :=
  E.F.flatPrivatePrograms_signFree E.saveNames rows number (E.run c).flat (E.installedPrivatePrograms rows c old) q
    (E.installedPrivatePrograms_signFree rows c old h)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)
    (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- Every site on every selected outer history has positive private
observation signs. -/
theorem historyPrivatePrograms_signFree (h : ∀ v, (base v).program.SignFree)
    (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index) :
    ∀ v, (M.historyPrivatePrograms rows number bottom base n hn q v).program.SignFree :=
  M.historyPrivatePrograms_forall rows number bottom base (fun _ => Site.SignFree)
    (fun n hn c old prior => (M n hn).privatePrograms_signFree (rows n hn) c old number prior) h n hn q

variable (q : (packHistory bottom M.epoch T).Index)
/-- The physically flattened terminal host retains the positive signs of its
current program on the selected outer history. -/
theorem terminalPrivatePrograms_signFree (h : ∀ v, (base v).program.SignFree) :
    ∀ v, (M.terminalPrivatePrograms rows number bottom base q v).program.SignFree :=
  M.historyPrivatePrograms_signFree rows number bottom base h T le_rfl q

/-- The actual final owner-sorted cell directory has no private sign toggle,
including all original site tables and all selected paid tables. -/
theorem terminalDirectory_signFree (h : ∀ v, (base v).program.SignFree) :
    let N := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
    let state := fun v => (M.terminalPrivatePrograms rows number bottom base q v).program
    ∀ {ns ne np : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
      (portID : Fin ((fan S)^T) × P ↪ Fin np) (owner : Fin ns → ℕ) (cell : N.Site → ℕ)
      (c : ℕ) (reports : List (List ℕ)),
      (FinalCell.directory owner N cell siteID edgeID portID state c reports).SignFree := by
  intro N state ns ne np siteID edgeID portID owner cell c reports
  exact sortedDirectory_signFree N cell siteID edgeID portID owner state c reports
    (M.terminalPrivatePrograms_signFree rows number bottom base q h)

/-- For the actual complete bit assignment, the local signed contribution
is exactly the indicator of the passing observations, wiring and counts. -/
theorem terminalDirectory_weight_eq (h : ∀ v, (base v).program.SignFree) :
    let N := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
    let state := fun v => (M.terminalPrivatePrograms rows number bottom base q v).program
    ∀ {ns ne np : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
      (portID : Fin ((fan S)^T) × P ↪ Fin np) (owner : Fin ns → ℕ) (cell : N.Site → ℕ)
      (c : ℕ) (reports : List (List ℕ)) (bank : ℕ → Bool),
      let dir := FinalCell.directory owner N cell siteID edgeID portID state c reports
      dir.weight bank = if ∃ os, dir.observations bank = some os ∧
        (∀ r ∈ dir.records, r.Valid dir.boxes bank) ∧ CellSparse.countsValid bank reports os then 1 else 0 := by
  intro N state ns ne np siteID edgeID portID owner cell c reports bank dir
  exact (M.terminalDirectory_signFree rows number bottom base q h siteID edgeID portID owner cell c reports).weight_eq bank

end Machine

end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteSewnFieldScalarBounds

/-! # Relative scalar bounds after restoring the old field site's supplied intervals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew CellSparse FiniteDiagonal

/-- A staged zero or equality row contains only unit tags, its width, and
the actual starting positions of the selected old and new intervals. -/
theorem Interval.marked_le (p : Interval) (s : Site) {n : ℕ} (old : p.oldStart+p.width ≤ s.incoming)
    (new : ∀ j, p.source=some j → j+p.width ≤ n) :
    ∀ a ∈ marked (p.record s), a.2 ≤ max 1 (s.size+n) := by
  intro a ha
  cases h : p.source with
  | none =>
    rw [Interval.record,h] at ha
    change a ∈ [(Kind.plain,0),(.plain,1),(.plain,p.width),(.bitAddress,s.work+p.oldStart),(.plain,0),(.plain,1)] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [Site.size] <;> omega
  | some j =>
    rw [Interval.record,h] at ha
    exact Slice.marked_le ⟨p.oldStart,j,p.width⟩ s old (new j h) a ha

/-- The maximum of the previous scalar bound and the actual successor site
extent controls all retained and newly appended row operands. -/
theorem stage_scalarBound (s : Site) {n U : ℕ} (before : s.ScalarBound U) (runs : List Interval)
    (read : Fin s.incoming → Option (Fin n)) (cover : Covers runs read) :
    (stage s n runs).ScalarBound (max U (max 1 (s.size+n))) := by
  intro a ha
  rw [Site.markedWords,stage_rows,List.flatMap_append,List.mem_append] at ha
  rcases ha with old | extra
  · exact (before a old).trans (le_max_left ..)
  · obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp extra
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact (p.marked_le s (cover.oldFit p hp) (cover.newFit p hp) a h).trans (le_max_right ..)

variable {D : ℕ} {A P Free Cable U : Type} [Fintype A] [Fintype P] [Fintype Cable] [Fintype U]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    {be bp : ℕ} (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp)
    {F : Type*} [Field F] {T : N.Tables F} (S : FieldSiteDirectory N T)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "site₀" => sewnSite N lane B gw freeLane owner aligned edge port S

/-- Apply the scalar bound to the actual private sewn site. The published
incoming widths and the genuine `programRead` provide every interval bound. -/
theorem sewnSite_scalarBound (v : N.Site) {bound : ℕ} (old : (S.site v).ScalarBound bound) :
    (site₀ v).ScalarBound (max bound (max 1 (site₀ v).size)) :=
  let f := programRead N lane B gw freeLane owner aligned edge port S v
  stage_scalarBound (S.site v) old (intervals f) f (intervals_cover f)

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFragmentPadding

/-! # Grouped port coverage in the complete physical sparse stream

Crossing-cable words precede every grouped external port in a cell. Hence the
live delivery pass completely determines which lanes of a grouped port are
represented, and the private sparse decoder inserts zero in every other lane.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.Directory Packing.CellAddresses BorderVNP.Cube RoutingISA.SparseExterior
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0029 (end_le_start)
open scoped Classical

variable {D R V g C m n : ℕ} (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
    {lp : ℕ → ℕ × ℕ} (place : LivePlacement N cell edgeID portID lp)

include place in
/-- In the actual bank a crossing word is completely before any grouped port
attached to that same cell, for either orientation. -/
theorem endpoint_before_free (side : Bool) (e : N.CrossingEdge cell) (a : FreeBlock R V)
    (here : endpointCell N cell side e = cell (N.attach a)) :
    endpointRow N cell edgeID portID side e+N.width e.val ≤ (lp (a.1.val*V+a.2.val)).2 := by
  let c := cell (N.attach a)
  let first := endpointWord N cell c side e here
  let last : Supplied N cell c := .inr ⟨a,rfl⟩
  have order : suppliedRow N cell c edgeID portID first < suppliedRow N cell c edgeID portID last := by
    rw [endpointWord_id]
    change (if side then m else 0)+(edgeID e.val).val < (m+m)+(portID a).val
    have := (edgeID e.val).isLt
    cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  rw [endpointRow_at N cell edgeID portID c side e here,place a]
  exact end_le_start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) order

variable {l : HostScatter.Layout} {mem : ℕ → ℕ} (rows : CableRows N cell edgeID portID l mem)

include place rows in
/-- A bit in either physical cable pass cannot alias a bit of a free word. -/
theorem cable_not_free_lane (side : Bool) {q : Quad} (hq : q ∈ (List.range l.count).filterMap (cable l mem side))
    (i : Fin q.width) (a : Σ _ : FreeBlock R V, Fin g) : q.atBit i ≠ laneAddress lp a := by
  obtain ⟨k,hk,lookup⟩ := List.mem_filterMap.mp hq
  obtain ⟨e,_,_,rfl⟩ := (cable_some_iff rows (List.mem_range.mp hk) side q).mp lookup
  intro hit
  have hc := congrArg Prod.fst hit
  change (endpointCell N cell side e).val = (lp (a.1.1.val*V+a.1.2.val)).1 at hc
  have source := congrArg Prod.fst (place a.1)
  have here := Fin.ext (hc.trans source)
  have hprior := endpoint_before_free N cell edgeID portID place side e a.1 here
  have hs := congrArg Prod.snd hit
  change endpointRow N cell edgeID portID side e+i.val = (lp (a.1.1.val*V+a.1.2.val)).2+a.2.val at hs
  have hi : i.val < N.width e.val := i.isLt
  omega

variable {r w link entries desc : ℕ}
local notation "dir" => freeDirectory R r w link V g entries desc

include rows in
/-- In the complete three-pass stream a grouped lane is present if and only
if it is a physical literal or pin port. -/
theorem stream_lane_iff (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (pp suppliedCell : ℕ → ℕ × ℕ) (livePlace : LivePlacement N cell edgeID portID suppliedCell)
    (supplied : ℕ → ℕ) (counts : ∀ c : Fin C, supplied c.val = suppliedSize N cell c)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (a : Σ _ : FreeBlock R V, Fin g) :
    (∃ q ∈ stream l mem supplied ((dir).directory pp suppliedCell), ∃ i : Fin q.width,
      q.atBit i = laneAddress suppliedCell a) ↔ ∃ z : FreePort R r w, freeLane hg room z = a := by
  let base := fun c => mem (l.cells+2*c+1)
  have data := liveQuads_lane_iff (desc := desc) N cell edgeID portID hg room pp suppliedCell supplied base
    privateAfter livePlace counts a
  constructor
  · rintro ⟨q,memq,i,h⟩
    rcases List.mem_append.mp memq with hc | hd
    · rcases List.mem_append.mp hc with hs | ht
      · exact ((cable_not_free_lane N cell edgeID portID livePlace rows false hs i a) h).elim
      · exact ((cable_not_free_lane N cell edgeID portID livePlace rows true ht i a) h).elim
    · exact data.mp ⟨q,hd,i,h⟩
  · intro h
    obtain ⟨q,hq,i,eq⟩ := data.mpr h
    exact ⟨q,List.mem_append_right _ hq,i,eq⟩

/-- Stable bucketing retains exactly the bit positions at the selected cell. -/
theorem spans_atBit_iff (qs : List Quad) (data : ℕ → ℕ → Bool) (addr : ℕ × ℕ) :
    (∃ s ∈ spans qs data addr.1, ∃ i : Fin s.bits.length, s.start+i.val = addr.2) ↔
      ∃ q ∈ qs, ∃ j : Fin q.width, q.atBit j = addr := by
  constructor
  · rintro ⟨s,mems,i,hi⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mems
    obtain ⟨member,atCell⟩ := List.mem_filter.mp hq
    exact ⟨q,member,⟨i.val,by simpa [Quad.span] using i.isLt⟩,Prod.ext (of_decide_eq_true atCell) hi⟩
  · rintro ⟨q,hq,j,eq⟩
    have c := congrArg Prod.fst eq
    change q.cell = addr.1 at c
    refine ⟨q.span data,List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hq,by simp [c]⟩,rfl⟩,
      ⟨j.val,by simp [Quad.span]⟩,?_⟩
    exact congrArg Prod.snd eq

include rows in
/-- After the actual sparse decoder has expanded the full physical stream,
all omitted lanes of the grouped words read zero, including exterior-field
gaps and the unused end of the final tile. -/
theorem expand_unused_lane (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (pp suppliedCell : ℕ → ℕ × ℕ) (livePlace : LivePlacement N cell edgeID portID suppliedCell)
    (supplied : ℕ → ℕ) (counts : ∀ c : Fin C, supplied c.val = suppliedSize N cell c)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (data : ℕ → ℕ → Bool) (tail : List Bool) (a : Σ _ : FreeBlock R V, Fin g)
    (unused : a ∉ Set.range (freeLane hg room)) :
    let addr := laneAddress suppliedCell a
    let qs := stream l mem supplied ((dir).directory pp suppliedCell)
    let ss := spans qs data addr.1
    Ordered (supplied addr.1) 0 ss → (expand (supplied addr.1) tail 0 ss)[addr.2]? = some false := by
  intro addr qs ss order
  have noSpan : ¬∃ s ∈ ss, ∃ i : Fin s.bits.length, s.start+i.val = addr.2 := by
    rw [spans_atBit_iff qs data addr,stream_lane_iff (desc := desc) N cell edgeID portID rows hg room
      pp suppliedCell livePlace supplied counts privateAfter a]
    exact unused
  have cap := live_base_fits N cell edgeID portID livePlace supplied counts a.1
  have hi : addr.2 < supplied addr.1 := (Nat.add_lt_add_left a.2.isLt _).trans_le cap
  have missed (s : Span) (hs : s ∈ ss) : ¬(s.start ≤ addr.2 ∧ addr.2 < s.stop) := by
    rintro ⟨lo,upper⟩
    change addr.2 < s.start+s.bits.length at upper
    exact noSpan ⟨s,hs,⟨addr.2-s.start,by omega⟩,Nat.add_sub_of_le lo⟩
  simpa only [Nat.sub_zero] using expand_gap_read (supplied addr.1) tail order (Nat.zero_le addr.2) hi missed

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFragmentBoundaryRead

/-! # Decoding every actual crossing-wire lane of a supplied cell

The native fragment has an absolute pointer to the same bit whose local
address is the canonical typed supplied ordinal of the evaluator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.Directory Packing.CellAddresses BorderVNP.Cube RoutingISA.SparseExterior
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0274 (ordinal_val)
open scoped Classical

variable {D C m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {cell : N.Site → Fin C} {edgeID : N.Edge ↪ Fin m} {portID : P ↪ Fin n}
    {l : HostScatter.Layout} {mem : ℕ → ℕ} (rows : CableRows N cell edgeID portID l mem)
    (supplied : ℕ → ℕ) (deliveries : List Row) (data : ℕ → ℕ → Bool)

include rows

/-- Each actual crossing bit occurs in the complete three-pass stream of
its cell, at its evaluator ordinal and at the host's absolute data pointer. -/
theorem spans_boundary_lane (c : Fin C) (u : Boundary N cell c) (j : Fin (N.width u.val.val)) :
    let pos := (suppliedOrdinal N cell c edgeID portID (.inl u) j).val
    ∃ s ∈ spans (stream l mem supplied deliveries) data c.val, ∃ i : Fin s.bits.length,
      s.start+i.val = pos ∧ s.source+i.val = mem (l.cells+2*c.val+1)+pos ∧ s.bits[i.val] = data c.val pos := by
  intro pos
  obtain ⟨side,here⟩ : ∃ side : Bool, endpointCell N cell side u.val = c := by
    rcases u.property with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let q := actualQuad N cell edgeID portID l mem side u.val
  have hq := cablePass_cover rows side u.val (Nat.zero_lt_of_lt j.isLt)
  have member : q ∈ stream l mem supplied deliveries := by
    apply List.mem_append_left
    cases side
    · exact List.mem_append_left _ hq
    · exact List.mem_append_right _ hq
  have atCell : q.cell = c.val := congrArg Fin.val here
  have atBit : q.start+j.val = pos := by
    rw [show q.start = endpointRow N cell edgeID portID side u.val from rfl,
      endpointRow_at N cell edgeID portID c side u.val here]
    exact (ordinal_val N cell edgeID portID c (.inl u) j).symm
  have len : (q.span data).bits.length = q.width := by simp [Quad.span]
  have loc := (stream_located l mem supplied deliveries q member).2
  refine ⟨q.span data,List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨member,by simp [atCell]⟩,rfl⟩,
    ⟨j.val,j.isLt.trans_eq len.symm⟩,atBit,?_,?_⟩
  · change q.source+j.val = _
    rw [loc,atCell,Nat.add_assoc,atBit]
  · simp [Quad.span,atCell,atBit]

/-- Reading the private expanded bank at a crossing lane yields exactly
the bit supplied to the physical evaluator at that typed address. -/
theorem expand_boundary_lane_read (c : Fin C) (u : Boundary N cell c) (j : Fin (N.width u.val.val))
    (tail : List Bool) :
    let pos := (suppliedOrdinal N cell c edgeID portID (.inl u) j).val
    let ss := spans (stream l mem supplied deliveries) data c.val
    Ordered (supplied c.val) 0 ss → (expand (supplied c.val) tail 0 ss)[pos]? = some (data c.val pos) := by
  intro pos ss order
  obtain ⟨s,hs,i,addr,_,bit⟩ := spans_boundary_lane rows supplied deliveries data c u j
  have read := expand_span_read (supplied c.val) tail order (show s ∈ ss from hs) i
  simpa only [Nat.sub_zero,addr,bit] using read

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryChosenProjectedReserved

/-! # Decoding the augmented public program on an arbitrary shared-header exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots VerifierNetwork
open RoutingISA RoutingISA.Pins GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit
open Shortening Adaptive Packing Epoch.Round RoutingISA.Evaluator
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0290 (PinClear.read)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines a link n e : ℕ}
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
variable (S : SiteData teams r reg 32 W a) (fit : fitsWith physical reg 32 r W a teams link n e)
variable (valuation entry totals : Fin (teams+1) → ℕ) (old : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)
variable [NeZero dim] {sched : Normalized.SiteSchedule paid} {level rounds : ℕ}
    {PortName X : Type} [Fintype PortName] [Fintype X] {bits : PortName → ℕ} {shape : ℕ → Shape}
    {PinsW : ℕ → Type} [∀ j, Fintype (PinsW j)] {deep : sched.floor+1+sched.drop*rounds ≤ level}
    {good : ∀ j, EnrichedOuter.State sched level PortName bits shape PinsW j → Prop}
    {InnerW : ℕ → ℕ → Type} [∀ j i, Fintype (InnerW j i)] {ww : ℕ → ℕ → ℕ}
    (M : EnrichedOuter.Machine deep good InnerW ww)
    (leaf : Admissible good 0) (bottom : Frame X (PinsW 0)) (x : X → Bool) (input : bottom.eval x = leaf.val.words)
    {reserve o b : ℕ} (widths : ℕ → ℕ) (order : ∀ j, EnrichedOuter.Machine.Guess sched level ww j ≃ Fin (widths j))
    (fits : broadcastWidth (fan sched) widths rounds ≤ reserve)
    {A : ℕ → Type} [∀ j, Fintype (A j)] (pick : ∀ j, PinsW j → A j)
    (aug : Steps (fan sched) rounds A (EnrichedOuter.Machine.Guess sched level ww))
    (project : StepsProject pick aug M.steps)
    (front : Frame X (A 0)) (front_eq : front.eval x ∘ pick 0 = bottom.eval x)
    (emit : Frame ((X ⊕ Fin reserve) ⊕ A rounds) (Fin o × Fin b))
variable (D : Packing.Directory.Layout)
local notation "history" => PackedHistoryCircuit.compile aug rounds le_rfl (repeatLeaf (fan sched) front rounds)
local notation "slots" => broadcastOrder (fan sched) widths order rounds
local notation "nativeCode" => M.nativeCode leaf bottom x input widths order fits
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=reg) physical a link L.header
local notation "fresh" => StartupArena.next arena + 7*D.candidates
variable (gateCeiling : ℕ)
local notation "table" => reservedGeometryTable history slots fits emit x gateCeiling
local notation "off" => StartupArena.literal arena/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size table) o b*W) r
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extWords" => fun u : Fin (teams+1) => Allocation.fields (old u) fresh reserve (Table.size table) o b off ell
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extWords u)
local notation "geometryBits" => fun _ : Fin (teams+1) => GeometryAdvice.serialized (GeometryAdvice.packet (w := W)
  fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
variable (boot : GeometryAdvice.Stripe) (bootBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
local notation "start" => freeStartWith physical r 32 reg W n
local notation "sites" => reader.startupSitesWith physical P S place fit D boot st bootBits geometryBits strings L.header
variable {claimsDim : ℕ} (word : Fin reserve → Bool) (decl : List Bool) (countBits extra : ℕ)
variable (claims : Fin (teams+1) → Fin claimsDim → ℕ)
local notation "hdr" => JointHeader.padded (JointHeader.evaluation (List.ofFn word++decl) countBits claims) extra

include project front_eq in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
/-- The augmented geometry program accepts precisely the original public history codes,
even on an arbitrary assignment of the other exterior wires. All its physical
pin guesses, retained boot operands and terminal RAM rows belong to the same
history as the one decoded from the common header. -/
theorem ChosenReader.projected_profile_startupReservedCommonWith
    (gateFit : (geometryTable history slots fits emit x).size ≤ gateCeiling) (length : (hdr).length = L.header)
    (wire : Exterior teams r link → Bool)
    (common : ∀ b, (L.exteriorEquiv wire).broadcast b = JointHeader.headerBits hdr length) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot st) (copies : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve gateCeiling o b W < 2^W) :
    let T := sites
    let B := reader.siteOperandsWith physical P S place fit L.header u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let exterior := wire
    let F := G.processorFields u pin exterior B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    let returned := Returns (Evaluator.withStartup pinGeometry) pub mac bank initial
    let time := jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
      GeometryAdviceRate.ticks gateCeiling reserve o b W)
    let dest := Allocation.dest fresh reserve gateCeiling o b
    (Nonempty returned ↔ ∃! q, (nativeCode q).val = word) ∧
    ∀ q, (nativeCode q).val = word → ∃ paths : (Fin B.layout.guessWidth → Bool) ≃ returned, ∀ guess,
      let out := paths guess
      let mem := out.val.2.2
      out.val.1.flatMap TeamRAM.Event.choices = List.ofFn guess ∧ traceCost out.val.1 ≤ time ∧ signedWeight out.val.1 = 1 ∧
      (∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
        JointHeader.BootHeaderState F f B.advice p pub hdr z saved ∧
        ∀ i < (arena).next, mem i = Pins.preparedMemory B.layout (Pins.extendGuess guess) saved B.layout.count i) ∧
      JointHeader.FlatAt mem f.dst hdr ∧
      (∃ passed, (nativeCode).symm ⟨profileRAM mem f.dst,passed⟩ = q) ∧
      ∀ i, readings mem (dest+i.val) = ParseBatchSort.value (fun j => emit.eval
        (Sum.elim (Sum.elim x word) (output aug rounds le_rfl (repeatLeaf (fan sched) front rounds) x (M.packBits leaf rounds le_rfl q))) (i,j)) := by
  intro T B p pub G exterior F f initial returned time dest
  have program := reader.profile_startupReservedCommonWith (gap := 7*D.candidates) physical P S fit valuation entry totals old L history
    slots fits emit x gateCeiling gateFit D boot bootBits strings word decl countBits extra claims length wire common u pin mac bank regions copies width endFits
  obtain ⟨accept,outputs⟩ := M.projected_native_profile_outputs leaf bottom x input widths order fits pick aug project front front_eq emit word
    (Evaluator.withStartup pinGeometry) B.layout.guessWidth pub mac bank initial time dest program
  refine ⟨accept,fun q eqn => ?_⟩
  obtain ⟨E,hE⟩ := outputs q eqn
  refine ⟨E,fun guess => ?_⟩
  obtain ⟨bitsEq,ticks,sign,post,rows⟩ := hE guess
  obtain ⟨tr,z,saved,run,bootState,memEq⟩ := post
  have original := reader.siteOperands_arenaWith physical P S fit valuation entry totals extWords L u
  have clear := (arena_pin_clear arena u (adviceOffsetWith physical r 32 reg W n) p).2.2
  rw [← original] at clear
  have chdr : PinClear B.layout f.dst (hdr).length := length ▸ clear
  have before : f.dst+(hdr).length ≤ (arena).next := by
    rw [length]
    change (arena).broadcastBase+L.header ≤ (arena).next
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase
    exact Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)
  have copy : JointHeader.FlatAt (E guess).val.2.2 f.dst hdr := fun i =>
    (memEq (f.dst+i.val) (by have h := i.isLt; omega)).trans
      ((PinClear.read chdr (Pins.extendGuess guess) saved i.val i.isLt).trans (bootState.header i))
  have hw : 0<W := by
    have ceiling : (arena).next < 2^W := by
      apply lt_of_le_of_lt _ endFits
      unfold Allocation.stop Allocation.packed Allocation.dense Allocation.dest Allocation.temp
      omega
    have one : 1 ≤ (arena).next := by rw [StartupArena.next_eq]; omega
    by_contra! h
    have power := one.trans_lt ceiling
    rw [Nat.eq_zero_of_le_zero h] at power
    omega
  have copyQ := copy
  rw [← eqn] at copyQ
  have decoded := M.copied_profile_RAM leaf bottom x input widths order fits hw q decl claims copyQ
  exact ⟨bitsEq,ticks,sign,⟨tr,z,saved,run,bootState,memEq⟩,copy,decoded.1,rows⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteIncidentSum

/-! # The exterior width charged to one native team by the compact routing table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical RoutingISA Finset
open Packing.Directory (Row)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0379 (atOrdinal)

variable {q a R : ℕ}

set_option maxHeartbeats 900000 in
/-- The actual compact ordinal charges each remote row to this team only if it
sends or receives that row. The outgoing data charge is taken in physical
directory order; shared and incoming charges are collected over its owned groups. -/
theorem incident_le (data : List Row) (owner : ℕ → Fin (R+1)) (blocks K h : ℕ)
    (D : LengthDeclaration a q) (group : Fin q → Fin (R+1)) (recvGroup : Fin data.length → Fin q)
    (matchOwner : ∀ i : Fin data.length, owner data[i.val].cell = group (recvGroup i))
    (team : Fin (R+1)) :
    (∑ i : Fin (data.length+q.choose 2), (combinedRow data owner blocks K h D group i.val).exteriorWidth team.val) ≤
      (data.map (fun r => if r.team = team.val then r.width else 0)).sum +
        ∑ x : Fin q, if group x = team then SharedRows.incident blocks K h D x +
          (∑ i : Fin data.length, if recvGroup i = x then data[i.val].width else 0) else 0 := by
  let sent (i : Fin data.length) := if data[i.val].team = team.val then data[i.val].width else 0
  let recv (x : Fin q) (i : Fin data.length) := if group x = team then
    if recvGroup i = x then data[i.val].width else 0 else 0
  let shared (x : Fin q) (p : Symbols q) := if group x = team then
    if x = p.val.1 ∨ x = p.val.2 then SharedRows.reserved blocks K h D p else 0 else 0
  have sends : (data.map (fun r => if r.team = team.val then r.width else 0)).sum = ∑ i, sent i := by
    conv_lhs => rw [← List.ofFn_get data,List.map_ofFn,List.sum_ofFn]
    rfl
  have chargeData (i : Fin data.length) : (dataRow owner data[i.val]).exteriorWidth team.val ≤ sent i+∑ x, recv x i := by
    have credit : (∑ x : Fin q, recv x i) = if group (recvGroup i) = team then data[i.val].width else 0 := by
      rw [sum_eq_single (recvGroup i)]
      · simp [recv]
      · intro x _ ne
        simp [recv,Ne.symm ne]
      · simp
    rw [credit]
    by_cases sender : data[i.val].team = team.val <;> by_cases receiver : group (recvGroup i) = team
    all_goals simp [dataRow,TableRow.exteriorWidth,sent,matchOwner,sender,receiver,Fin.val_inj]
    all_goals split_ifs <;> omega
  have chargeShared (p : Symbols q) : (sharedRow blocks K h D group p).exteriorWidth team.val ≤ ∑ x, shared x p := by
    unfold TableRow.exteriorWidth
    split
    next test =>
      have hit : group p.val.1 = team ∨ group p.val.2 = team := by simpa [sharedRow,Fin.val_inj] using test.2
      rcases hit with left | right
      · calc
          _ = shared p.val.1 p := by simp [sharedRow,shared,left]
          _ ≤ ∑ x, shared x p := single_le_sum (f := fun x => shared x p) (fun _ _ => Nat.zero_le _) (mem_univ _)
      · calc
          _ = shared p.val.2 p := by simp [sharedRow,shared,right]
          _ ≤ ∑ x, shared x p := single_le_sum (f := fun x => shared x p) (fun _ _ => Nat.zero_le _) (mem_univ _)
    · exact Nat.zero_le _
  let f (e : Fin data.length ⊕ Symbols q) :=
    (e.elim (fun i => dataRow owner data[i.val]) (sharedRow blocks K h D group)).exteriorWidth team.val
  calc
    _ = ∑ e, f e := ((ordinal data.length q).sum_comp _).symm.trans
      (sum_congr rfl fun e _ => congrArg (fun r : TableRow => r.exteriorWidth team.val) (atOrdinal ..))
    _ = (∑ i, (dataRow owner data[i.val]).exteriorWidth team.val) +
        ∑ p, (sharedRow blocks K h D group p).exteriorWidth team.val := Fintype.sum_sum_type f
    _ ≤ (∑ i, (sent i+(∑ x, recv x i))) + ∑ p, ∑ x, shared x p :=
      Nat.add_le_add (sum_le_sum fun i _ => chargeData i) (sum_le_sum fun p _ => chargeShared p)
    _ = (∑ i, sent i) + ∑ x, ((∑ p, shared x p) + ∑ i, recv x i) := by
      rw [sum_add_distrib,sum_comm (f := fun i x => recv x i),sum_comm (f := fun p x => shared x p),sum_add_distrib]
      omega
    _ = _ := by
      rw [sends]
      congr 1
      apply sum_congr rfl
      intro x _
      by_cases hit : group x = team <;> simp [shared,recv,SharedRows.incident,hit]

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteWrittenVolume

/-! # Bounds for the physical routing table

Every populated demand originates on one of the actual teams. The budget check
bounds the sum of the physical widths of those demands and of the strict shared
lists because the histogram counts each demand once and each shared list twice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical GroupWeights RoutingISA RoutingISA.Transmission TeamContraction Packing.Directory

/-- A populated private row comes from an occupied block of the reserved processor tails.
A live row comes from the enumerated team in its candidate index. -/
theorem populated_sender (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (processors : 0 < d.processors) (fields : 0 < d.fields)
    (storage : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    (r : Row) (populated : r ∈ d.directory pp lp) : r.team < d.teams := by
  obtain ⟨i,hi,rfl,pos⟩ := (d.mem_directory_iff pp lp r).mp populated
  by_cases branch : i < 2*d.entries
  · simp only [Packing.Directory.Layout.row,ite_eq_left branch] at pos ⊢
    let start := (i/2)*d.description
    let proc := start/(d.literal/2)+i%2
    let part := slice start d.description (d.literal/2) (i%2)
    change 0 < part.2 at pos
    have bit := (mem_slice_iff start d.description (d.literal/2) (i%2) part.1).mp
      (show part.1 ≤ part.1 ∧ part.1 < part.1+part.2 by omega)
    have entry : i/2 < d.entries := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (by omega)
    have high : start+d.description ≤ d.entries*d.description := by
      rw [show start+d.description = (i/2+1)*d.description by simp [start,Nat.add_mul]]
      exact Nat.mul_le_mul_right _ entry
    have lt : proc*(d.literal/2) < d.teams*d.processors*(d.literal/2) :=
      lt_of_le_of_lt bit.2.2.1 (lt_of_lt_of_le bit.2.1 (high.trans storage))
    exact (Nat.div_lt_iff_lt_mul processors).mpr (Nat.lt_of_mul_lt_mul_right lt)
  · simp only [Packing.Directory.Layout.row,ite_eq_right branch,Packing.Directory.Layout.liveRow] at ⊢
    apply (Nat.div_lt_iff_lt_mul processors).mpr
    apply (Nat.div_lt_iff_lt_mul fields).mpr
    apply (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ (d.literal/d.block+1))).mpr
    change i < 2*d.entries + d.teams*d.processors*d.fields*(d.literal/d.block+2) at hi
    change i-2*d.entries < d.teams*d.processors*d.fields*(d.literal/d.block+2)
    omega

/-- The aggregate group histogram dominates the scheduler's unscaled sum of widths.
This remains true for shared lists whose two symbol owners are the same team. -/
theorem widths_le_weights {A : Type*} [Fintype A] {l : GroupWeights.Layout} {mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {label : Fin l.cells → Label (n+1) l.groups}
    {recv : A → Fin l.cells} {width : A → ℕ} (image : PhysicalImage l mem blocks b K h D label recv width) :
    (∑ i, width i) + (∑ p, SharedRows.reserved blocks K h D p) ≤
      ∑ i ∈ Finset.range l.groups, l.weight mem i := by
  rw [← Fin.sum_univ_eq_sum_range]
  have hist := Finset.sum_le_sum (s := Finset.univ) (f := fun s : Fin l.groups =>
    SharedRows.incident blocks K h D s + SharedRows.dataAt (label ∘ recv) width D.1 s)
    (g := fun s => l.weight mem s.val) (fun s _ => by
      rw [image.weight_eq_groupWords s,SharedRows.groupWords,dite_eq_left s.isLt,TeamNative.scaledWeight]
      simp only [Fin.eta]
      omega)
  rw [Finset.sum_add_distrib,SharedRows.sum_incident,SharedRows.sum_dataAt] at hist
  omega

/-- The native aggregate guard provides word room for the scheduler's exact
width sum at the returned team schedule. -/
theorem widths_fit_of_guard {A : Type*} [Fintype A] {l : GroupWeights.Layout} {t : TeamNative.Layout}
    {orig mem : ℕ → ℕ} {n blocks b K h w X : ℕ} {D : LengthDeclaration n l.groups}
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}
    (image : PhysicalImage l orig blocks b K h D label recv width)
    (schedule : ScheduleResult l t orig mem) (guard : (TeamBudget.Layout.mk (t.r+1) X t.totals).Passes mem)
    (room : (TeamBudget.Layout.mk (t.r+1) X t.totals).totalLimit < 2^w) :
    (∑ i, width i) + (∑ p, SharedRows.reserved blocks K h D p) < 2^w :=
  lt_of_le_of_lt ((widths_le_weights image).trans ((schedule.passes_iff X).mp guard).2) room

/-- The allocated word envelope for the native budget test includes its aggregate cap. -/
theorem budgetLimit_fit {budget : TeamBudget.Layout} {frame w : ℕ} (fit : budget.Fits frame w) :
    budget.totalLimit < 2^w :=
  lt_of_le_of_lt (Nat.div_le_self _ _) fit.allScaled

/-- Match the width sum of the semantic prefix to the physical group inventory,
at the actual published seven-word demand directory. -/
theorem published_width_sum {w : ℕ} (dir : LabelIndex.Layout) (m : VPVNP.BurstRAM.Memory w)
    (data : List Row) (head : ℕ) (count : dir.deliveryCount = data.length)
    (before : head+9 < dir.deliveries)
    (fits : ∀ i : Fin data.length, ∀ a ∈ data[i.val].words, a < 2^w) :
    (∑ i : Fin data.length, data[i.val].width) = ∑ j : Fin dir.deliveryCount,
      (LabelIndex.deliveryAt dir (readings (ISA.publish m head dir.deliveries data)) j.val).2 := by
  rw [Packing.CableTriples.published_deliveryWidth_eq dir m data head count before fits]
  conv_rhs => rw [← List.ofFn_get data,List.map_ofFn,List.sum_ofFn]
  rfl

/-- A genuine populated directory and checked physical group histogram furnish all
label and aggregate bounds consumed by the native router. -/
theorem rowsFit_of_schedule {l : GroupWeights.Layout} {t : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h w X : ℕ} {D : LengthDeclaration n l.groups}
    (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (processors : 0 < d.processors) (fields : 0 < d.fields)
    (storage : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    (owners : ℕ → Fin (t.r+1)) (group : Fin l.groups → Fin (t.r+1))
    {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
    {recv : A → Fin l.cells} {width : A → ℕ}
    (image : PhysicalImage l orig blocks b K h D label recv width)
    (schedule : ScheduleResult l t orig mem) (guard : (TeamBudget.Layout.mk (t.r+1) X t.totals).Passes mem)
    (room : (TeamBudget.Layout.mk (t.r+1) X t.totals).totalLimit < 2^w)
    (volume : (∑ i : Fin (d.directory pp lp).length, (d.directory pp lp)[i.val].width) = ∑ a, width a)
    (tab : TableLayout) (count : tab.count = (d.directory pp lp).length+l.groups.choose 2)
    (teams : t.r+1 = tab.teams) (sources : d.teams = t.r+1) :
    tab.RowsFit w (combinedRow (d.directory pp lp) owners blocks K h D group) := by
  apply rowsFit _ _ _ _ _ _ _ tab count teams
  · intro i
    rw [← sources]
    exact populated_sender d pp lp processors fields storage _ (List.getElem_mem i.isLt)
  · rw [volume]
    exact widths_fit_of_guard image schedule guard room

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTrackedPowerHosts

/-! # Exact original host of a tracked power slot throughout normalized shortening -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseReplay

open Crossing Shortening Shortening.Adaptive Packing PackedHistoryCircuit.Normalized Diagonal.ExternalSew
open scoped Classical
set_option maxHeartbeats 1200000

variable {k steps exp D m : ℕ} [NeZero D] {I P Team Param Gadget K E : Type}
    [Fintype I] [Fintype Team] [Fintype Param] [Field K] [Field E]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin steps → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : PackedHistoryCircuit.Normalized.Program (B := B) e view) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget) (save : Saved F)

/-- The finite team digits of the normalized power-slot owner. -/
local instance hostPowerTeams {n : ℕ} : Fintype (Port k Team n) := Replay.batchFinite k Team n

/-- Original unary owner as a vertex of the nested disjoint union of the exact leaf packs. -/
noncomputable def originalPowerSite (leaf : A 0 → Pack D P bits K) :
    (n : ℕ) → (a : Leaves k (A 0) n) → Replay.Inputs (fun z => (leaf z).layout) Team Param Gadget exp n a →
      PowerSlot (Port k Team n) Param exp → (parallelLeaves leaf n a).layout.Site
  | 0, _, t, w => t.words.site w
  | n+1, a, t, w => ⟨w.1.1,originalPowerSite (leaf := leaf) n (a w.1.1) (t w.1.1) (w.1.2,w.2)⟩

private noncomputable abbrev leaf := fun z => (view 0 z).pack
private noncomputable abbrev net := fun n (z : A n) => (view n z).pack.layout

/-- The selected private tables, arbitrary specialization of the scalar IDs, dense input
order and dense output save all preserve the true original power-slot owner. -/
theorem replay_power_site (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (input : Replay.Inputs (net (view := view) 0) Team Param Gadget exp n a)
    (q : (F.system.histories n hn a).Index) (w : PowerSlot (Port k Team n) Param exp) :
    (Replay.publicReplay F.system (net (view := view)) (move F y hy pos save) n hn a input q).words.site w =
      (normalizedAncestry F save n hn a q).site (originalPowerSite (leaf (view := view)) n a input w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let h := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,h⟩
    let c := fun j : Fin k => (F.system.layer n).state ((F.system.histories n h.le (a j)).term (q.1 j))
    let host := (normalizedStage e (F.stage i c) q.2).trans (Retains.store (save i c q.2))
    exact congrArg (fun v => host.site ⟨w.1.1,v⟩) (ih h.le (a w.1.1) (input w.1.1) (q.1 w.1.1) (w.1.2,w.2))

omit [NeZero D] [Field K] in
/-- The nested original owner resolves to the correct flat leaf and its own private
power position, using the same row-major child digits as the physical outer ports. -/
theorem originalPowerSite_flat (leaf : A 0 → Pack D P bits K) (n : ℕ) (flat : Fin (k^n) → A 0)
    (input : ∀ j, Tracked Team Param Gadget exp (leaf (flat j)).layout)
    (w : PowerSlot (Port k Team n) Param exp) :
    let z := portEquiv k Team n w.1
    originalNames leaf n flat (originalPowerSite leaf n (leavesEquiv k _ n flat)
      (Replay.flatInputs (fun a => (leaf a).layout) n flat input) w) =
      ⟨z.1,(input z.1).words.site (z.2,w.2)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let sub := fun j => flat (copyIndex k n (w.1.1,j))
    have h := ih sub (fun j => input (copyIndex k n (w.1.1,j))) (w.1.2,w.2)
    exact congrArg (fun z : (j : Fin (k^n)) × (leaf (sub j)).layout.Site =>
      (⟨copyIndex k n (w.1.1,z.1),z.2⟩ : (parallelPacks fun j => leaf (flat j)).layout.Site)) h

/-- Actual owner site of a power bit on a flattened, saved, publicly selected epoch. -/
theorem flat_power_site (flat : Fin (k^steps) → A 0)
    (input : ∀ j, Tracked Team Param Gadget exp (view 0 (flat j)).pack.layout)
    (q : F.Hist flat) (w : PowerSlot (Fin (k^steps) × Team) Param exp) :
    (Replay.publicFlat F.system (net (view := view)) (move F y hy pos save) steps le_rfl flat input q).words.site w =
      (normalizedHosts F save flat q).site ⟨w.1.1,(input w.1.1).words.site (w.1.2,w.2)⟩ := by
  let src := leaf (view := view)
  let wn : PowerSlot (Port k Team steps) Param exp := ((portEquiv k Team steps).symm w.1,w.2)
  let nested := Replay.flatInputs (fun z => (src z).layout) steps flat input
  have hn := replay_power_site F y hy pos save steps le_rfl (leavesEquiv k _ steps flat) nested q wn
  refine hn.trans (congrArg (normalizedAncestry F save steps le_rfl (leavesEquiv k _ steps flat) q).site ?_)
  apply (originalNames src steps flat).eq_symm_apply.mpr
  have hh := originalPowerSite_flat src steps flat input wn
  exact hh.trans (congrArg (fun z : Fin (k^steps) × Team =>
    (⟨z.1,(input z.1).words.site (z.2,w.2)⟩ : (parallelPacks fun j => src (flat j)).layout.Site))
    ((portEquiv k Team steps).apply_symm_apply w.1))

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteProfileTeamFront

/-! # The unique physical history prefix at a finite field team

The zero matrix-pin width in §3.4 leaves a single returning history for a valid
profile. Its exact register and memory pair carries the copied header, substituted
processor inputs, and emitted geometry words into the remaining field evaluator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Evaluator PackedHistoryCircuit
open FiniteEvaluator (weight weight_seq)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0345 (enterBody bodyReturnsEquiv prefixBounds)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0371 (weight_one selector_weight)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0379 (within_seq)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0290 (PinClear.read)

/-- The actual wide startup, selector and positive geometry prefix, linked in that order. -/
abbrev profileFront := dispatchTable wideStartup pinGeometry

variable {R r lit link inner n w o tapes states : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (u : Fin (R+1)) (ext : Exterior R r link → Bool)
variable (ib hb sb header dst : ℕ) (pub : Arg → Word w) (bank : Bank w)
variable (lib : Fin 8 → TeamSite.Macro Q Γ tapes states) (ret : FieldProcessor.Returns Q Γ K tapes 8) (fuel : ℕ)
local notation "mac" => TeamSiteEvents.macros lib fuel
local notation "fields" => Wiring.processorFields G u (Fin.elim0 : Fin 0 → Bool) ext ib hb sb
local notation "loc" => Wiring.pinLayout G u ib hb sb
local notation "transfer" => Wiring.transferFrame G u header dst
local notation "orig" => processorMemory fields w
local notation "Front" => Returns profileFront pub mac bank orig

/-- The finite pin chooser uses no fresh word on any team, including team zero. -/
theorem finite_guessWidth : (loc).guessWidth = 0 := by simp [Pins.Layout.guessWidth,Wiring.pinLayout]

/-- The only guess available at this physical field site. -/
def noPin : Fin (loc).guessWidth → Bool := fun i => False.elim (by have hi := i.isLt; have zero := finite_guessWidth G u ib hb sb; omega)

/-- A receipt for the actual returned prefix, with its native field scalar, paid time,
common copied header, complete low-memory semantics and physically written row words. -/
structure FrontReceipt (z : Front) (count : ℕ) (extension : Fin 81 → Word w) (bits : List Bool)
    (clock fresh origin : ℕ) (words : Fin o → ℕ) : Prop where
  unique (y : Front) : y = z
  bound : Within (wideStartupBudget w count+(transfer).readTicks+2+clock) 0 0 z.val.1
  weight : weight pub lib ret fuel profileFront bank z.val.1 = 1
  headerAt : JointHeader.FlatAt z.val.2.2 dst bits
  rows (i : Fin o) : readings z.val.2.2 (origin+i.val) = words i
  source : ∃ (snap : BootSnapshot G u Fin.elim0 ext ib hb sb header dst wideStartup pub mac bank)
      (hs : List (TeamRAM.Event w)) (ready : Bank w) (saved : Memory w)
      (step : Returns pinGeometry pub mac (Function.update ready 10 (saved dst)) saved),
    Runs pub mac readBroadcast snap.registers snap.mem hs ready saved ∧
    (transfer).Stable (readings ready) ∧ (saved dst).val = 1 ∧ JointHeader.FlatAt saved dst bits ∧
    (∀ i : Fin 31, saved ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
    (∀ i : Fin 81, saved ((pub 0).val+31+i.val) = extension i) ∧
    z.val = (dispatchPrefix transfer saved snap.events hs ++ step.val.1,step.val.2) ∧
    (∀ i < fresh, z.val.2.2 i = Pins.preparedMemory loc (Pins.extendGuess (noPin G u ib hb sb)) saved (loc).count i)

set_option maxRecDepth 3500 in
/-- For a given canonical exterior, this real processor prefix returns exactly when
its guard passes. On acceptance it has one chronology, with zero private choices. -/
theorem checked_front (count : ℕ) (extension : Fin 81 → Word w) (bits : List Bool) (ok : Prop)
    (clock fresh origin : ℕ) (words : Fin o → ℕ)
    (installed : CheckedProfileBoot G u Fin.elim0 ext ib hb sb header dst pub mac bank count extension bits ok
      clock fresh origin words) (before : dst+bits.length ≤ fresh) (clear : PinClear loc dst bits.length) :
    (Nonempty Front ↔ ok) ∧ (ok → ∃ z : Front,
      FrontReceipt G u ext ib hb sb header dst pub bank lib ret fuel z count extension bits clock fresh origin words) := by
  obtain ⟨snap,hs,ready,saved,bootTime,read,readTime,stable,mode,core,extended,flat,paths⟩ := installed
  have positive : (saved (transfer).dst).val ≠ 0 := by change (saved dst).val ≠ 0; omega
  let wrap := bodyReturnsEquiv (eval := pinGeometry) transfer snap.run (by decide) read stable positive
  have wrap_val (x : Returns pinGeometry pub mac (Function.update ready 10 (saved dst)) saved) :
      (wrap x).val = (dispatchPrefix transfer saved snap.events hs ++ x.val.1,x.val.2) := by
    change (snap.events++(hs++dispatchEvents transfer saved x.val.1),x.val.2) = _
    simp [dispatchPrefix,dispatchEvents,List.append_assoc]
  refine ⟨wrap.nonempty_congr.symm.trans paths.passes,?_⟩
  intro pass
  obtain ⟨E,effects⟩ := paths.outputs pass
  let empty := noPin G u ib hb sb
  let step := E empty
  let z := wrap step
  have guess := (effects empty).1
  have emptyList : List.ofFn empty = [] := by apply List.eq_nil_of_length_eq_zero; simpa using finite_guessWidth G u ib hb sb
  have noChoices : step.val.1.flatMap TeamRAM.Event.choices = [] := guess.trans emptyList
  have oneGuess (v : Fin (loc).guessWidth → Bool) : v=empty := by
    funext i; have hi := i.isLt; have zero := finite_guessWidth G u ib hb sb; omega
  have paid := (effects empty).2.1
  have pin := pinGeometry_within step.property paid
  have geometry : Within clock 0 0 step.val.1 := ⟨pin.cost,pin.length,fun e he => by
    rw [(List.flatMap_eq_nil_iff.mp noChoices) e he]; decide⟩
  obtain ⟨bc,ct⟩ := prefixBounds transfer snap.run (by decide) (by decide) read
  have loaded : snap.events.length+hs.length+2 ≤ wideStartupBudget w count+(transfer).readTicks+2 := by
    rw [snap.run.deterministic_cost (by decide)] at bootTime
    rw [read.deterministic_cost (by decide)] at readTime
    omega
  have full : Within (wideStartupBudget w count+(transfer).readTicks+2+clock) 0 0 z.val.1 := by
    rw [wrap_val,within_seq]
    exact ⟨⟨bc.cost.trans (by omega),bc.length,bc.choices⟩,
      ⟨geometry.cost.trans (by rw [ct]; omega),geometry.length,geometry.choices⟩⟩
  have phase : Runs pub mac (select pinGeometry) ready saved (dispatchEvents transfer saved step.val.1) step.val.2.1 step.val.2.2 :=
    (select_iff transfer pinGeometry ready saved stable).mpr ⟨_,rfl,by simp only [positive,ite_false]; exact step.property⟩
  have value : weight pub lib ret fuel profileFront bank z.val.1 = 1 := by
    change weight pub lib ret fuel (dispatchTable wideStartup pinGeometry) bank (snap.events++(hs++dispatchEvents transfer saved step.val.1)) = 1
    rw [dispatchTable,weight_seq pub lib ret fuel snap.run (read.seq phase),weight_seq pub lib ret fuel read phase,
      weight_one pub lib ret fuel snap.run (by decide) (by decide),weight_one pub lib ret fuel read (by decide) (by decide),
      one_mul,one_mul,selector_weight pub lib ret fuel transfer stable positive step.property]
    exact pinGeometry_pathProduct lib ret fuel step.property
  have low := paths.memory step empty guess
  refine ⟨z,fun y => ?_,full,value,?_,(effects empty).2.2.2,?_⟩
  · let chosen := E.trans wrap
    exact (chosen.apply_symm_apply y).symm.trans (congrArg chosen (oneGuess (chosen.symm y)))
  · apply flat.congr
    intro i
    exact (low _ (by have := i.isLt; omega)).trans (PinClear.read clear (Pins.extendGuess empty) saved i.val i.isLt)
  · exact ⟨snap,hs,ready,saved,step,read,stable,mode,flat,core,extended,wrap_val step,low⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end
