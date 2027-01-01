module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0435B
public import OAI.Computability.BorderVNP.PlaneProof.S0453
public import OAI.Computability.BorderVNP.PlaneProof.S0454B
public import OAI.Computability.BorderVNP.PlaneProof.S0431
public import OAI.Computability.BorderVNP.PlaneProof.S0455
public import OAI.Computability.BorderVNP.PlaneProof.S0409B
public import OAI.Computability.BorderVNP.PlaneProof.S0394
public import OAI.Computability.BorderVNP.PlaneProof.S0416B
public import OAI.Computability.BorderVNP.PlaneProof.S0336
public import OAI.Computability.BorderVNP.PlaneProof.S0456B
public import OAI.Computability.BorderVNP.PlaneProof.S0293
public import OAI.Computability.BorderVNP.PlaneProof.S0395

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalScheduledReportAllocation

/-! # One physical scanner allocation for all sampled source rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA DiagonalTallyAllocation
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0453 (from_cells from_bundles)

/-- A new sample of the same actual cell headers uses the same receiving
banks and the same owned-task output reservations, including for false counts. -/
theorem ReportAllocation.of_same {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {layout : ReportLayout} {cs ds : List (ReportCell layout)} {q : ReportCursor}
    (room : ReportAllocation pre post banks layout cs q) (same : eraseReportBits cs=eraseReportBits ds) :
    ReportAllocation pre post banks layout ds q := by
  let rows : ReportAssignments cs := ⟨ds,same.symm⟩
  let tape := (reportAssignmentEquiv cs).symm rows
  have eq : cellsOfTape cs tape=ds := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  rw [←eq]
  exact room.tape _ _

/-- Every power address read from a resampled report belongs to the original
source bundle. In particular its parameter ordinal and digit place are fixed. -/
theorem report_positions_of_same {layout : ReportLayout} {cs ds : List (ReportCell layout)}
    (same : eraseReportBits cs=eraseReportBits ds) {coordinate wordWidth : ℕ}
    (source : ∀ c∈cs, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<coordinate ∧ p.place<wordWidth) :
    ∀ c∈ds, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<coordinate ∧ p.place<wordWidth := by
  let rows : ReportAssignments cs := ⟨ds,same.symm⟩
  let tape := (reportAssignmentEquiv cs).symm rows
  have eq : cellsOfTape cs tape=ds := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  rw [←eq]
  intro c hc b hb p hp
  obtain ⟨origin,original,pos,rfl⟩ := from_cells _ cs 0 hc
  obtain ⟨bundle,member,offset,rfl⟩ := from_bundles _ origin.bundles _ hb
  exact source origin original bundle member p hp

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedPacketOwner

/-! # Native report ownership for the selected packet and its original sparse directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Diagonal Diagonal.CellEntries BorderVNP.Cube Cube.Physical NativeAssignments Packing.Inherited
open scoped Classical

variable {D C sv ne np r : ℕ} {P K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (site : N.Site ↪ Fin sv)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (state : Site.Programs N)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (bounds : dir.DestinationBounds) (cube : FixedCube K)
    {d : ℕ} (hd : 0<d) {volume : ℝ} {cap : ℕ}

local notation "list" => rows N cell edge port dir old live gap
local notation "recv" => receiver N cell edge port dir old live gap bounds
local notation3 (prettyPrint := false) "cost" => fun i : Fin (list).length => (list)[i.val].width

/-- The directory and packet use the same delivery ordinal and the same
conditional-mean labels. The packet labels can therefore be used directly
with a declaration read back at one candidate's entry. -/
theorem checkedDirectory_packetOwners {Team : Type} (teams : Fin (r+1) ≃ Team)
    (budget : PackedLabelBudget N cell recv cost volume cap (d^(cube.pred+1))) :
    let selected := checkedDirectory (r:=r) N cell site edge port state dir old live gap bounds cube hd budget
    let labels := (packet N cell edge port dir old live gap bounds cube teams hd budget).label
    selected.owners=(greedyOwner r cube.b cube.width labels recv cost) := rfl

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedNativeReportMarkBounds

/-! # Actual parameter and exponent indices on every original report sidecar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse Cover TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open Shortening.PublicCapacity
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar TeamScales
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {D axes d : ℕ} {ord : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    {state : Fin g} (W : WiredWitness G len D axes d ord state)
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (copies : ℕ)


/-- Genuine original sidecars name finite exponent places. A place fits in the
bit *index* of a machine word, as required for the dynamic decoder shift. -/
theorem seedReport_marks {w : ℕ} (c : Fin axes → Deck (d+2))
    (hr : 0<r) (word : logWidth r n ≤ w) (label : ∀ s, code s<2^w) :
    ∀ p∈W.seedPositions pos code sites edges ports c, p.parameter<2^w ∧ p.place<w := by
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  let start := 3*seedSiteCapacity n r axes d+Inherited.incoming (W.seedGrouped pos) c
  let j := W.sidecarEquiv pos code sites edges ports c start i
  obtain ⟨param,place,_⟩ := W.sidecarEquiv_fields pos code sites edges ports c start i
  have room : r*(2*len.val+1)+1 ≤ 2*n*r := by
    have slots : 2*len.val+2 ≤ 2*n := by have := len.isLt; omega
    nlinarith [Nat.mul_le_mul_left r slots]
  have limited : Nat.clog 2 (r*(2*len.val+1)+1) ≤ logWidth r n := by
    rw [public_logWidth]
    exact Nat.clog_mono_right _ room
  exact ⟨param.symm ▸ label j.val.1,place.symm ▸ j.val.2.isLt.trans_le (limited.trans word)⟩

end Packing.DeckGrid.WiredWitness

namespace DiagonalTallyCellReports.ReportDirectory

/-- The native filtering and stable grouping preserve the concrete bounds on
all parameter names and shift amounts, including empty source and cell rows. -/
theorem sourceCells_marks {J C w : ℕ} (l : ReportLayout) (home : Fin J → Fin C) (payload : Fin J → ReportBundle)
    (team : ℕ) (owner bank supplied wire : ℕ → ℕ) (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (fields : ∀ j, ∀ p∈(payload j).positions, p.parameter<2^w ∧ p.place<w) :
    ∀ c∈sourceCells l home payload team owner bank supplied wire digits,
    ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w := by
  intro c hc b hb
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
  change b ∈ (Packing.BundleDirectory.sourceRows home i).map payload at hb
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  exact fields j

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSupportedSeedRoster

/-! # Original power positions on an unverified local report tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

/-- Changing the bits of an occurrence preserves both its bundle ordinal
and its position inside that bundle when its occurrence widths agree. -/
def usePositionsOfCounts (xs ys : List ReportBundle) (equal : xs.map ReportBundle.useCount = ys.map ReportBundle.useCount) :
    UsePositions xs ≃ UsePositions ys := by
  let len : xs.length=ys.length := by simpa using congrArg List.length equal
  refine Equiv.sigmaCongr (finCongr len) (fun i => finCongr ?_)
  have atIndex := congrArg (fun us : List ℕ => us[i.val]?) equal
  have left : i.val<(xs.map ReportBundle.useCount).length := by simp
  have right : i.val<(ys.map ReportBundle.useCount).length := by simp [←len]
  rw [List.getElem?_eq_getElem left,List.getElem?_eq_getElem right] at atIndex
  simpa only [List.getElem_map,finCongr_apply_coe] using Option.some.inj atIndex

end DiagonalTallyCellReports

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
    {copies C T H : ℕ} (slot base : Fin N → ℕ) (bank : Fin N → ℕ → Bool)
    (home : Fin N → Fin C) (owner : Fin C → ℕ) (team : ℕ)
    (teams : Fin leaves × Fin copies ↪ Fin T) (params : GrammarLabel (Fin n × Bool) (Fin g) n ↪ Fin H)
    {l : ReportLayout} (rs : Fin C → ReportCell l)
local notation3 (prettyPrint := false) "source" => W.retainedBundle (copies := copies) position origin code sites edges ports
  channels groups slot base bank
local notation3 (prettyPrint := false) "staticRows" c => (BundleDirectory.sourceRows home (Fin.val c)).map source
local notation3 (prettyPrint := false) "Owned" => {c : Fin C // owner c=team}

/-- Each unary digit charged by this team corresponds to its own hidden
copy, true grammar parameter and binary place. Only the immutable source
roster and owner directory enter the proof. In particular, this works for
all assignments of the report bits, before the global subtotal check. -/
noncomputable def retainedOwnedPowerSlots
    (shape : ∀ c : {c : Fin C // owner c=team},
      (rs c.val).bundles.map ReportBundle.useCount = (staticRows c.val).map ReportBundle.useCount) :
    ((c : {c : Fin C // owner c=team}) × UsePositions (rs c.val).bundles) ↪
      PowerSlot (Fin T) (Fin H) (Nat.clog 2 (r*(2*d.val+1)+1)) := by
  classical
  let pick := (Fintype.equivFin Owned).symm
  let static (c : Fin C) := {rs c with bundles := staticRows c}
  let data := List.ofFn fun i => static (pick i).val
  let loc : Fin data.length ≃ Owned := (finCongr List.length_ofFn).trans pick
  have retained (i : Fin data.length) : data[i].bundles=staticRows (loc i).val := by
    simp [data,static,loc]
    rfl
  let slots := W.ownedPowerEmbedding position origin code sites edges ports (W.retainedReportStart position origin)
    source (fun _ => rfl) home owner team data loc retained (fun _ => rfl) teams params
    (fun c => staticRows c) retained
  exact (Equiv.sigmaCongrRight fun c : Owned => usePositionsOfCounts _ _ (shape c)).toEmbedding.trans slots

/-- Use the single team's stable source directory and its own live report
tape. Each stream offset can be taken directly from its compact scan. -/
noncomputable def localSourcePowerSlots (buffer supply privateWidth : ℕ → ℕ)
    (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool) (tape : ℕ → ℕ → Bool) (cursor : ℕ → ℕ) :
    let atCell := ReportDirectory.sourceCell l home source buffer supply privateWidth digits
    ((c : {c : Fin C // owner c=team}) × UsePositions ((atCell c.val.val).withTape
      (tape c.val.val) (cursor c.val.val)).bundles) ↪
      PowerSlot (Fin T) (Fin H) (Nat.clog 2 (r*(2*d.val+1)+1)) := by
  intro atCell
  apply W.retainedOwnedPowerSlots position origin code sites edges ports channels groups slot base bank
    home owner team teams params (fun c => (atCell c.val).withTape (tape c.val) (cursor c.val))
  intro c
  rw [ReportCell.withTape,tapeBundles_useCount]
  rfl

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedReportPrivateSlotBound

/-! # The actual allocated interval of every original signed report descriptor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses Directory Directory.PrivateBank RoutingISA
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0293 (prefix_le)
open scoped Classical

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)

/-- An actual original description occupies a subinterval of its receiving
cell's private descriptor store, after both the supplied inputs and report gap. -/
theorem private_description_interval (j : Fin dir.entries) :
    let c := cell (old j)
    let offset := (destination N cell edge port dir old live gap (.inl j)).2
    suppliedSize N cell c+gap ≤ offset ∧ offset+dir.description ≤ suppliedSize N cell c+gap+dir.entries*dir.description := by
  intro c offset
  let sc := Sum.elim (fun x : SuppliedWord N cell => x.1) (id : Fin C → Fin C)
  let sizes := Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap)
  let key := reserveID (C:=C) (suppliedID N cell edge port)
  let byRow (i : ℕ) := if h : i<dir.entries then (cell (old ⟨i,h⟩)).val else 0
  have decode (i : Fin dir.entries) : byRow i.val=(cell (old i)).val := dite_eq_left i.isLt
  have eq : offset=DataSlabs.size sc sizes c+PrivatePlacement.prefixCounts byRow dir.description j.val c.val :=
    base_private sc (cell ∘ old) key sizes dir.description byRow decode j
  have volume : DataSlabs.size sc sizes c=suppliedSize N cell c+gap := by
    rw [show DataSlabs.size sc sizes c=_ from reservedSize (fun x : SuppliedWord N cell => x.1) (supplyWidth N cell) gap c,
      dataSlabs_size]
  have prefixBound := prefix_le byRow dir.description j.val c.val
  have endBound := Nat.mul_le_mul_right dir.description (show j.val+1≤dir.entries from j.isLt)
  rw [Nat.add_mul,Nat.one_mul] at endBound
  omega

end Packing.RoutingOutputs.NativeDemands

namespace DiagonalTallyCellReports.ReportDirectory

open Crossing Packing Packing.CellAddresses Packing.BundleDirectory RoutingISA
open Packing.RoutingOutputs.NativeDemands
open scoped Classical

/-- All compact rows of an actual routed source have disjoint report and
descriptor regions once the report tail and per-cell volume fit the native
arena. The private header address is the one from the typed native demand. -/
theorem source_description_intervals {D C ns np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ns) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap start stride : ℕ) (l : ReportLayout) (src : Fin dir.entries → ReportBundle)
    (state : N.Site → Packing.Inherited.Site) (team : ℕ) (who size : ℕ → ℕ) (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (slots : ∀ j, (src j).header.siteSlot=start+(cell (old j)).val*stride+
      (destination N cell edge port dir old live gap (.inl j)).2)
    (strideBound : ∀ c : Fin C, suppliedSize N cell c+gap+dir.entries*dir.description ≤ stride) :
    let key := fun v => (cell v).val
    let rows := sourceCells l (cell ∘ old) src team who (fun c => start+c*stride) (fun n => suppliedSize N key n) size digits
    (∀ c∈rows,c.tailWidth≤gap) → SiteIntervals rows dir.description stride := by
  intro key rows tail c hc b hb
  have mem := hc
  change c ∈ ((List.range C).filter _).map _ at mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  change b ∈ (sourceRows (cell ∘ old) i).map src at hb
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
  have eq : (cell (old j)).val=i := mem_sourceRows.mp hj
  let home := cell (old j)
  have keyWidth : suppliedSize N key i=suppliedSize N cell home := by
    rw [←eq]
    exact (FiniteEvaluator.Merged.CellKey.bankSizes N cell Fin.valEmbedding home state).2.2
  have within := private_description_interval N cell edge port dir old live gap j
  have reportGap := tail _ hc
  have storage := strideBound home
  change start+i*stride+suppliedSize N key i+_≤(src j).header.siteSlot ∧
    (src j).header.siteSlot+dir.description ≤ start+i*stride+stride
  rw [slots,eq,keyWidth]
  dsimp only [home] at storage ⊢
  omega

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI

end
