module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0384
public import OAI.Computability.BorderVNP.PlaneProof.S0372
public import OAI.Computability.BorderVNP.PlaneProof.S0367
public import OAI.Computability.BorderVNP.PlaneProof.S0332
public import OAI.Computability.BorderVNP.PlaneProof.S0376
public import OAI.Computability.BorderVNP.PlaneProof.S0395
public import OAI.Computability.BorderVNP.PlaneProof.S0358
public import OAI.Computability.BorderVNP.PlaneProof.S0325
public import OAI.Computability.BorderVNP.PlaneProof.S0366

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedBankPublicBottom

/-! # Bank and scalar bounds of the routed finite-field seed

The physical field directory stores one scalar gadget per fine site, followed by
the actual fine ties and padding checks. Its single box reference and grouped
equalities give the public charge independently of the field table entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing Inherited BottomGridBank BottomReports CellAddresses GridBoxes CellSparse
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0331 (channelVolume bound_sum)

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable {F : Type*} [Field F] [Fintype F] (table : N.Tables F) (copies capFine cap : ℕ)
local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "inc" => incoming G v

omit [Field F] in
private theorem finiteBody_length (fit : GridBoxes.stride N cell v ≤ capFine)
    (room : Fintype.card {u : N.Site // cell u = v} + (capFine+inc) ≤ cap) :
    (scalarFactors N cell v siteID edgeID portID table ++
      wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine).length ≤ cap := by
  have padding := (GridPadding.factors_length_le pack v
    (channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v capFine)).trans
    (channelVolume N cell position width owner channelID groupID v)
  simp only [wiring,scalarFactors,List.length_append,List.length_map,siteList_length,
    fineTies,List.length_ofFn,fineZeros,List.length_range]
  unfold GridBoxes.stride at fit ⊢
  omega

omit [Field F] in
/-- Resource bounds for an arbitrary finite-field fine table in its true birth program.
The scalar bound includes the published copy stride even when there are zero copies. -/
theorem finiteBorn_bankBounds (fit : GridBoxes.stride N cell v ≤ capFine)
    (room : Fintype.card {u : N.Site // cell u = v} + (capFine+inc) ≤ cap) :
    let s := finiteBorn N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
      table copies capFine fit
    s.publicNodes ≤ 1036*(1+Fintype.card (BottomRepeat.Row G v)) ∧ s.expandedLoad ≤ copies*(2*cap) ∧
      s.ScalarBound (max (max 2 (max copies cap)) (max 1 s.size)) := by
  intro s
  let box := scalarFactors N cell v siteID edgeID portID table ++
    wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine
  have length := finiteBody_length N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
    table capFine cap fit room
  have slab : capFine+inc ≤ cap := (Nat.le_add_left ..).trans room
  refine ⟨BottomRepeat.bornWith_publicNodes G channelID groupID v copies capFine (capFine+inc) box,
    BottomRepeat.bornWith_expandedLoad G channelID groupID v copies capFine (capFine+inc) box cap slab length,?_⟩
  intro a ha
  have h := BottomRepeat.bornWith_scalarBound G channelID groupID v copies capFine (capFine+inc) box le_rfl a ha
  change a.2 ≤ max 2 (max copies (max (capFine+inc) s.size)) at h
  omega

omit [Field F] in
/-- Full one-copy cost of the trivalent finite-field seed, including the stored comparison
matrix for each gadget and the resolved factor sweep of the private box. -/
theorem finiteBorn_staticNodes (fit : GridBoxes.stride N cell v ≤ capFine)
    (room : Fintype.card {u : N.Site // cell u = v} + (capFine+inc) ≤ cap)
    (degree : ∀ u, Fintype.card (FieldDirectory.Lane N u) ≤ 3) :
    (finiteBorn N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
      table copies capFine fit).staticNodes ≤ 1036*(1+Fintype.card (BottomRepeat.Row G v))+12+810487*cap := by
  let box := scalarFactors N cell v siteID edgeID portID table ++
    wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine
  have length : box.length ≤ cap := finiteBody_length N cell position pack width owner lane aligned siteID edgeID
    portID channelID groupID v table capFine cap fit room
  have mass (f : Factor) (mem : f ∈ box) : f.staticMass ≤ 81 := by
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
      simp only [scalarFactor,Factor.staticMass,scalarAddresses,FieldDirectory.rowIds,List.length_ofFn]
      have w := degree u.val
      have size := Nat.pow_le_pow_right (by decide : 0 < 2) w
      exact (Nat.mul_le_mul (Nat.succ_le_succ w) (Nat.succ_le_succ size)).trans (by decide)
    · simp only [wiring,List.mem_append,fineTies,List.mem_ofFn,fineZeros,List.mem_map,GridPadding.factors] at h
      rcases h with ((⟨k,rfl⟩|⟨k,_,rfl⟩)|⟨k,_,rfl⟩) <;> simp [compareUse,GridPadding.zeroFactor,Factor.staticMass]
  have static := (bound_sum box Factor.staticMass 81 mass).trans (Nat.mul_le_mul_left _ length)
  have sweep := (bound_sum box (fun f => 10000*f.staticMass) 810000
    (fun f h => Nat.mul_le_mul_left _ (mass f h))).trans (Nat.mul_le_mul_left _ length)
  apply BottomRepeat.bornWith_static_charge G channelID groupID v copies capFine (capFine+inc) box cap
  · rw [BottomRepeat.bornWith_storedMass]
    omega
  · rw [BottomRepeat.bornWith_boxMass]
    omega

end Packing.FiniteBottom

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch Shortening Packing Packing.DeckGrid Packing.PhysicalEpochs
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction GridPlacement Shortening.PreparedBins
open ParseBatch ParseBatchVerifier Prewire VPVNP Inherited BottomGridBank BottomReports
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] [Fintype K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) {R r t pins link inner n g d : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {len : Fin n} {state : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (table : (W.routedFine position).Tables K) (copies : ℕ)

/-- Use the routed grid's equality instance in the public incidence directories. -/
noncomputable local instance finiteSeedDeckEq {q l : ℕ} : DecidableEq (Fin q → Deck (l+2)) := Classical.decEq _

local notation "axes" => Fintype.card (Cube D)
local notation "V₀" => GridHosts.tileCount axes d
local notation "width₀" => fun _ : Fin V₀ => GridHosts.inputBlockWidth r n axes d
local notation "lane₀" => GridHosts.wiredLane G V₀ Fintype.card_pos
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "degree" => Fintype.card (Direction axes)
local notation "H₀" => seedChannelWidth n r axes d
local notation "cap₀" => seedBoxCapacity n r axes d degree
local notation "fineCap" => 3*seedSiteCapacity n r axes d
local notation "channels" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G axes d order position copies)
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin V₀))

/-- The finite-field seed table on the schedule's published repeated grid. -/
noncomputable abbrev finiteSeedPack :=
  FiniteBottom.bottomPack K (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) table copies

/-- Actual finite-field bottom lineages with the seed frame's channel and group row names. -/
noncomputable abbrev finiteSeedPrograms :=
  FiniteBottom.bottomPrograms K (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channels groups table copies fineCap (W.seed_stride_le position)

local notation "pr" => finiteSeedPrograms W position siteID edgeID portID table copies
local notation "bottom" => finiteSeedPack W position table copies

set_option maxHeartbeats 1200000 in
/-- Both tile caps and the scalar invariant at the actual finite-field bottom. Each
physical tile uses the full cell's width and exactly the visits of its own repeated box. -/
theorem finiteSeedPrograms_bounds :
    let route := seedRoutes S G d order position copies (Pack.table bottom)
    SiteCap route (Site.Programs.bankFields pr) false (seedPublicBase degree) ∧
    SiteCap route (Site.Programs.bankFields pr) true
      (seedPublicBase degree + copies*(2*cap₀+(2*degree+1)*H₀)) ∧
    ∀ v, (pr v).program.ScalarBound (max (max 2 (max copies cap₀)) (max 1 (pr v).program.size)) := by
  intro route
  have metric (v) := FiniteBottom.finiteBorn_bankBounds (W.routedFine position) (cell position W.route) position pack₀
    width₀ order lane₀ (W.seedLane_aligned position) siteID edgeID portID channels groups v table copies fineCap cap₀
    (W.seed_stride_le position v) (show _ ≤ cap₀ from by
      change Fintype.card {u : (W.routedFine position).Site // cell position W.route u = v} +
        (fineCap + incoming (W.seedGrouped position) v) ≤ cap₀
      have h := W.seedBorn_room position v
      unfold bottomStride at h
      omega)
  let coord := GridShape.coordinate (d := d+1) (factorEnum D).symm
  have test (tile) : (fun v => reduceMove (d+1) (route.origin v) = tile) = (fun v => v = coord.symm tile) := by
    funext v
    have origin : reduceMove (d+1) (route.origin v) = coord v :=
      seed_origin S G d order position copies (Pack.table bottom) v
    exact (congrArg (· = tile) origin).trans (propext coord.eq_symm_apply.symm)
  have cells (v) :
      (pr v).program.publicNodes ≤ 1036*(2*degree+2) ∧ (pr v).program.expandedLoad ≤ copies*(2*cap₀) := by
    have card : Fintype.card (BottomRepeat.Row (W.seedGrouped position) v) ≤ 2*degree+1 :=
      seed_row_count G axes d order position copies v
    have row : 1+Fintype.card (BottomRepeat.Row (W.seedGrouped position) v) ≤ 2*degree+2 := by omega
    exact ⟨(metric v).1.trans (Nat.mul_le_mul_left _ row),(metric v).2.1⟩
  refine ⟨?_,?_,fun v => (metric v).2.2⟩
  · intro tile
    rw [test tile]
    change 1 + localRecords (seedBundle G axes d order position copies) false
      (Site.Programs.bankFields pr).prior (Site.Programs.bankFields pr).payload (fun v => v = coord.symm tile) ≤ _
    refine (congrArg (1+·) (seed_localRecords G axes d order position copies false
      (Site.Programs.bankFields pr).prior (Site.Programs.bankFields pr).payload (coord.symm tile))).le.trans ?_
    have pub := (cells (coord.symm tile)).1
    simp only [Site.Programs.bankFields,Subdivision.publicProgramData,boxCost,recordCost,Bool.false_eq_true,ite_false,seedPublicBase]
    omega
  · intro tile
    rw [test tile]
    change 1 + localRecords (seedBundle G axes d order position copies) true
      (Site.Programs.bankFields pr).prior (Site.Programs.bankFields pr).payload (fun v => v = coord.symm tile) ≤ _
    refine (congrArg (1+·) (seed_localRecords G axes d order position copies true
      (Site.Programs.bankFields pr).prior (Site.Programs.bankFields pr).payload (coord.symm tile))).le.trans ?_
    obtain ⟨pub,work⟩ := cells (coord.symm tile)
    have input := Nat.mul_le_mul_left copies (seed_capacity_le n r axes d).1
    simp only [Site.Programs.bankFields,Subdivision.publicProgramData,boxCost,recordCost,ite_true,seedPublicBase]
    nlinarith only [pub,work,input]

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0358 (seedDegree)

set_option maxHeartbeats 1200000 in
/-- The complete one-copy directory and all private repeated visits fit the published expanded
base budget on the same native finite-field grid, for either choice of record mode. -/
theorem finiteSeedPrograms_full_within (ex : Bool) (dB : ℕ) :
    let route := seedRoutes S G d order position copies (Pack.table bottom)
    SiteCap route (Site.Programs.fullFields pr) ex (baseMass degree cap₀ H₀ copies dB) := by
  intro route tile
  let coord := GridShape.coordinate (d := d+1) (factorEnum D).symm
  let v := coord.symm tile
  have address (u) : reduceMove (d+1) (route.origin u) = coord u :=
    seed_origin S G d order position copies (Pack.table bottom) u
  have test : (fun u => reduceMove (d+1) (route.origin u) = tile) = (fun u => u = v) := by
    funext u
    exact (congrArg (· = tile) (address u)).trans (propext coord.eq_symm_apply.symm)
  have room : Fintype.card {u : (W.routedFine position).Site // cell position W.route u = v} +
      (fineCap + incoming (W.seedGrouped position) v) ≤ cap₀ := by
    have h := W.seedBorn_room position v
    unfold bottomStride at h
    omega
  have h := FiniteBottom.finiteBorn_staticNodes (W.routedFine position) (cell position W.route) position pack₀
    width₀ order lane₀ (W.seedLane_aligned position) siteID edgeID portID channels groups v table copies fineCap cap₀
    (W.seed_stride_le position v) room (seedDegree W position)
  have card : Fintype.card (BottomRepeat.Row (W.seedGrouped position) v) ≤ 2*degree+1 :=
    seed_row_count G axes d order position copies v
  have static : (pr v).program.staticNodes ≤ 1036*(2*degree+2)+12+810487*cap₀ :=
    h.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 1036
      (show 1+Fintype.card (BottomRepeat.Row (W.seedGrouped position) v) ≤ 2*degree+2 by omega)) 12) _)
  have work : (pr v).program.expandedLoad ≤ copies*(2*cap₀) :=
    (FiniteBottom.finiteBorn_bankBounds (W.routedFine position) (cell position W.route) position pack₀
      width₀ order lane₀ (W.seedLane_aligned position) siteID edgeID portID channels groups v table copies fineCap cap₀
      (W.seed_stride_le position v) room).2.1
  rw [test]
  refine (congrArg (1+·) (seed_localRecords G axes d order position copies ex
    (Site.Programs.fullFields pr).prior (Site.Programs.fullFields pr).payload v)).le.trans ?_
  have input := Nat.mul_le_mul_left copies (seed_capacity_le n r axes d).1
  cases ex with
  | false =>
    simp only [Site.Programs.fullFields,boxCost,recordCost,Bool.false_eq_true,ite_false,Nat.add_zero,baseMass,seedPublicBase]
    omega
  | true =>
    simp only [Site.Programs.fullFields,boxCost,recordCost,ite_true,baseMass,seedPublicBase]
    nlinarith only [static,work,input]

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFinalCellTaggedGuard

/-! # Recovering the tagged observation fiber from the checked cell bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

variable {inc : ℕ} (L : Site.Lineage inc)

/-- The original private work occupies the initial portion of the physically
staged site word, before the inherited and final incidence intervals. -/
def originalWord (slab : Fin L.program.size → Bool) (j : Fin L.birth.work) : Bool :=
  slab ((j.castLE L.retention.work_le).castAdd L.program.incoming)

/-- A correctly retained site yields its actual birth work at this prefix. -/
theorem originalWord_complete (inputs : Fin L.program.incoming → Bool) (orig : Fin L.birth.work → Bool) :
    L.originalWord (Fin.append (L.retention.complete inputs orig) inputs) = orig := by
  funext j
  change Fin.append (L.retention.complete inputs orig) inputs ((j.castLE L.retention.work_le).castAdd _) = orig j
  rw [Fin.append_left]
  exact L.retention.complete_prefix inputs orig j

end Packing.Inherited.Site.Lineage

namespace Packing.Inherited.FinalCell

open Crossing CellAddresses CellSparse BankBoxOrdinal Diagonal.CellEntries
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits' : P → ℕ}
variable (N : Network D P bits') (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
variable (portID : P ↪ Fin np) (state : Site.Programs N) (owner : Fin ns → ℕ)
variable (c : ℕ) (g : Fin (guessedSize N cell c) → Bool) (x : Fin (suppliedSize N cell c) → Bool)

private abbrev progs := fun v : N.Site => (state v).program
private abbrev widths := fun v : N.Site => (state v).program.size

/-- True final incidence vector of a site in this cell, in the local program's
input order. -/
noncomputable abbrev currentInput (v : {v : N.Site // cell v=c}) :=
  Placement.canonical N cell c edgeID portID v g x ∘ Fin.cast (state v.val).size

/-- Given the original private bits selected at this term, the real final guard
accepts exactly the canonical retained and incident lanes of all nonzero tagged
sites. The checked output is their genuine observation list in the native stable
order, including successful occurrences whose field value specializes to zero. -/
theorem guarded_tagged_iff {Param Gadget : Type*} (number : Gadget ↪ ℕ)
    (tag : N.Site → Entry Param Gadget) (compatible : (v : N.Site) → (Fin (state v).birth.work → Bool) → Prop)
    (read : (v : {v : N.Site // cell v=c}) → (state v.val).birth.TagRead
      ((state v.val).retention.readInput (currentInput N cell edgeID portID state c g x v))
      (compatible v.val) (tag v.val) number)
    (reports : List (List ℕ)) (ho : ∀ v, owner (siteID v)=cell v)
    (birthLocal : ∀ v, (state v).birth.Local) (schema : ∀ v, (state v).program.Schema)
    (relative : ∀ v, (state v).program.RelativeBoxes)
    (a : Fin (siteSize N cell c (widths N state)) → Bool)
    (selected : ∀ v : {v : N.Site // cell v=c}, compatible v.val ((state v.val).originalWord
      (siteWords N cell c siteID (widths N state) a v))) (out : List (Bool × Option ℕ)) :
    let live := sites siteID owner c
    let mem := lookup (bank N cell c (widths N state) g a x)
    let obs := fun v : N.Site => if hv : cell v=c then (read ⟨v,hv⟩).observations else []
    (directory owner N cell siteID edgeID portID (progs N state) c reports).guardedObservations mem = some out ↔
      live.flatMap obs = out ∧ ∀ v (hv : v∈live),
        let vv : {v : N.Site // cell v=c} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
        let input := currentInput N cell edgeID portID state c g x vv
        tag v ≠ 0 ∧ siteWords N cell c siteID (widths N state) a vv =
          Fin.append ((state v).retention.complete input (read vv).work) input := by
  intro live mem obs
  apply (guarded_birth_iff N cell siteID edgeID portID state owner c reports ho birthLocal schema relative g a x out).trans
  let word := siteWords N cell c siteID (widths N state) a
  let input := currentInput N cell edgeID portID state c g x
  have see (v : {v : N.Site // cell v=c}) (orig : Fin (state v.val).birth.work → Bool) (chunk : List (Bool × Option ℕ))
      (birth : (state v.val).birth.observe (bits orig ((state v.val).retention.readInput (input v)))=some chunk)
      (placed : word v = Fin.append ((state v.val).retention.complete (input v) orig) (input v)) :
      tag v.val≠0 ∧ orig=(read v).work ∧ chunk=(read v).observations := by
    have raw := selected v
    have recovered := (congrArg (state v.val).originalWord placed).trans ((state v.val).originalWord_complete (input v) orig)
    exact ((read v).read orig chunk (recovered ▸ raw)).mp birth
  constructor
  · rintro ⟨chunks,flat,checked⟩
    have each (v : N.Site) (hv : v∈live) :
        let vv : {v : N.Site // cell v=c} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
        (tag v ≠ 0 ∧ word vv = Fin.append ((state v).retention.complete (input vv) (read vv).work) (input vv)) ∧
          chunks v = obs v := by
      let vv : {v : N.Site // cell v=c} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
      obtain ⟨orig,birth,placed⟩ := checked v hv
      obtain ⟨passed,eq,seen⟩ := see vv orig (chunks v) birth placed
      refine ⟨⟨passed,eq ▸ placed⟩,?_⟩
      simpa only [obs,dite_eq_left (show cell v=c from vv.property)] using seen
    exact ⟨(List.flatMap_congr fun v hv => (each v hv).2.symm).trans flat,fun v hv => (each v hv).1⟩
  · rintro ⟨flat,all⟩
    refine ⟨obs,flat,?_⟩
    intro v hv
    let vv : {v : N.Site // cell v=c} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
    have hit := all v hv
    refine ⟨(read vv).work,?_,hit.2⟩
    exact ((read vv).read _ _ (read vv).chosen).mpr ⟨hit.1,rfl,dite_eq_left (show cell v=c from vv.property)⟩

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalEnrichedEpochTags

/-! # Private birth observations after one entire compiled enriched epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Diagonal.ExternalSew Diagonal.CellEntries Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Site.Programs PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

universe u

variable {D m start T exp : ℕ} [NeZero D] {K E P Team Param Gadget : Type} [Field K] [Field E] [Fintype P]
    [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, State S start P bits shape W t → Prop} {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T}
    {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (F : Epoch.{u} deep ht good V w) (rows : F.F.SiteRows) {oldCap newCap : ℕ}
    (oldPort : Port (fan S) P t ↪ Fin oldCap) (nextPort : Port (fan S) P (t+1) ↪ Fin newCap)
    (layout : F.FieldRows rows oldPort nextPort)
    (y : e.Entry → E) (hy : ∀ p : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry p = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y p = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)


include layout in
/-- All retained private tapes in the active outer epoch implement the
specialized tag on every local input, while enforcing precisely the original
independent choices at its retained child hosts. -/
theorem privatePrograms_tagModels (tag : ∀ j : Fin (fan S), @Tracked _ _ _ (Port (fan S) Team t) Param Gadget (Replay.batchFinite (fan S) Team t) inferInstance exp ((c j).val.pack.layout))
    (pred : ∀ j : Fin (fan S), (c j).val.pack.layout.Site → (ℕ → Bool) → Prop)
    (prior : ∀ j, TagModels (c j).val.pack.layout (c j).val.rows.edge oldPort (old j) (@Tracked.tags _ _ _ (Port (fan S) Team t) Param Gadget (Replay.batchFinite (fan S) Team t) inferInstance exp _ (tag j)) num (pred j)) (q : F.F.Hist (F.run c).flat) :
    TagModels (F.term c q).val.pack.layout (F.term c q).val.rows.edge nextPort
      (F.privatePrograms rows c old (num ∘ pos) q) (@Tracked.tags _ _ _ (Port (fan S) Team (t+1)) Param Gadget (Replay.batchFinite (fan S) Team (t+1)) inferInstance exp _ (EnrichedOuterReplay.emit F y hy pos c tag q)) num
      (carryPred (enrichedEpochHosts (F.run c) F.saveNames q).site (fun v => pred v.1 v.2)) := by
  let : Fintype (Port (fan S) Team t) := Replay.batchFinite (fan S) Team t
  let : Fintype (Port (fan S) Team (t+1)) := Replay.batchFinite (fan S) Team (t+1)
  let run := F.run c
  let initial := F.installedPrivatePrograms rows c old
  let input i := EnrichedSiteReplay.installed run i (tag i)
  let kept i := enrichedInstalledHosts run.flat run.initialSites run.originalPack i
  let p i := carryPred (kept i).site (pred i)
  have model := F.F.flatPrivatePrograms_tagModels F.saveNames rows layout.layout y hy pos num run.flat initial input p
    (F.installedPrivatePrograms_tagModels rows oldPort nextPort layout c old num tag pred prior) q
  let keep := normalizedHosts F.F (namesStorage F.F F.saveNames) run.flat q
  have joint : carryPred keep.site (fun v => p v.1 v.2) =
      carryPred (enrichedEpochHosts run F.saveNames q).site (fun v => pred v.1 v.2) :=
    (congrArg (carryPred keep.site) (carryPred_parallel kept (fun v => pred v.1 v.2)).symm).trans
      (carryPred_trans (Retains.parallel kept).site keep.site (fun v => pred v.1 v.2))
  have changed := TagModels.changePrivate (instFintypeProd (Fin (fan S)) (Port (fan S) P t))
    (portFintype (k:=fan S) (P:=P) (b:=t+1)) (F.term c q).val.pack.layout (layout.layout.edges S.rounds (run.root q))
    (Flat.portRows S.rounds (rows.ports S.rounds)) (F.F.flatPrivatePrograms F.saveNames rows (num ∘ pos) run.flat initial q)
    (@Tracked.tags _ _ _ (Port (fan S) Team (t+1)) Param Gadget (Replay.batchFinite (fan S) Team (t+1)) inferInstance exp _ (EnrichedOuterReplay.emit F y hy pos c tag q)) num _ model
  have result := TagModels.renumber (F.term c q).val.pack.layout (layout.layout.edges S.rounds (run.root q)) (Flat.portRows S.rounds (rows.ports S.rounds))
    (F.privatePrograms rows c old (num ∘ pos) q) (@Tracked.tags _ _ _ (Port (fan S) Team (t+1)) Param Gadget (Replay.batchFinite (fan S) Team (t+1)) inferInstance exp _ (EnrichedOuterReplay.emit F y hy pos c tag q)) num _ changed
    (F.term c q).val.rows.edge nextPort layout.outputCap layout.outputPortCap (layout.outputRows c q) layout.outputPorts
  intro v
  exact (result v).congrPred fun g => Iff.of_eq (congrFun (congrFun joint v) (extendWork g))

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedEncodedCellIncidence

/-! # The true finite owner's incoming wire and port bits at the native cell numeral -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing CellAddresses CellSparse
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0386 (wire port)

variable {D m np C : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin C) (c : Fin C) (state : N.Site → Site)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin np)
local notation3 "key" => fun v => (cell v).val
local notation3 "size" => fun v => (state v).size
local notation3 "widths" => FinalReports.bank_sizes N cell state c

/-- Encoding the cell by its physical numeral preserves every incident cable
and argument port of its canonical incoming vector, including loops. -/
theorem canonical_nat (v : {v : N.Site // cell v=c}) (g : Fin (guessedSize N cell c) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) :
    Placement.canonical N key c.val edgeID portID ⟨v.val,congrArg Fin.val v.property⟩
      (g ∘ Fin.cast widths.1) (x ∘ Fin.cast widths.2.2) =
      Placement.canonical N cell c edgeID portID v g x := by
  let a : Fin (siteSize N cell c size) → Bool := fun _ => false
  let vv : {v : N.Site // key v=c.val} := ⟨v.val,congrArg Fin.val v.property⟩
  apply congrArg₂ (inputWords N edgeID portID v.val)
  · funext e j
    have num := wire_at N key c.val edgeID portID size (g ∘ Fin.cast widths.1) (a ∘ Fin.cast widths.2.1)
      (x ∘ Fin.cast widths.2.2) vv e j
    rw [bank_nat N cell c state g a x,wire N cell c edgeID portID state v e] at num
    exact num.symm.trans (wire_at N cell c edgeID portID size g a x v e j)
  · funext p j
    have num := port_at N key c.val edgeID portID size (g ∘ Fin.cast widths.1) (a ∘ Fin.cast widths.2.1)
      (x ∘ Fin.cast widths.2.2) vv p j
    rw [bank_nat N cell c state g a x,port N cell c edgeID portID state v p] at num
    exact num.symm.trans (port_at N cell c edgeID portID size g a x v p j)

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFragmentValues

/-! # Full restored evaluator bank and report tail -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

/-- The decoder copies the original report suffix after restoring all logical slots. -/
theorem expand_append_tail (width : ℕ) (tail : List Bool) (pos : ℕ) (ss : List Span) :
    expand width tail pos ss = expand width [] pos ss ++ tail := by
  induction ss generalizing pos with
  | nil => simp [expand]
  | cons s ss ih => simp [expand,ih,List.append_assoc]

end RoutingISA.SparseExterior

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited BorderVNP.Cube
open Cube.Physical RoutingISA.SparseExterior
open scoped Classical

variable {D R r w link V g C m n entries desc : ℕ} (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
    {l : HostScatter.Layout} {mem : ℕ → ℕ} (rows : CableRows N cell edgeID portID l mem)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ) (supplied : ℕ → ℕ)
    (place : LivePlacement N cell edgeID portID lp) (counts : ∀ c : Fin C, supplied c.val = suppliedSize N cell c)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (input : FreePort R r w → Bool) (ends : Bool → LiveBit N cell → Bool)

local notation "bank" => fillFree hg room input (fun _ => false)
local notation "data" => endData N cell edgeID portID bank ends
local notation "dir" => freeDirectory R r w link V g entries desc
local notation "quads" => stream l mem supplied (Layout.directory dir pp lp)

include rows place counts privateAfter in
/-- At every typed ordinal, restored bits give the true evaluator's external
argument with distinct routed crossing ends and zero in unused grouped lanes. -/
theorem expand_endSupply_bit (c : Fin C) (tail : List Bool) (k : Fin (suppliedSize N cell c))
    (order : Ordered (supplied c.val) 0 (spans quads data c.val)) :
    (expand (supplied c.val) tail 0 (spans quads data c.val))[k.val]? =
      some (Placement.endSupply N cell c edgeID portID bank ends k) := by
  obtain ⟨u,j,rfl⟩ := suppliedOrdinal_surj N edgeID portID cell c k
  rw [← endData_at]
  rcases u with u | p
  · exact expand_boundary_lane_read rows supplied _ data c u j tail order
  · let a : Σ _ : FreeBlock R V, Fin g := ⟨p.val,j⟩
    let pos := laneAddress lp a
    let k := suppliedOrdinal N cell c edgeID portID (.inr p) j
    have addr := placedOrdinal N cell edgeID portID place c p j
    change laneAddress lp a = (c.val,k.val) at addr
    by_cases h : a ∈ Set.range (freeLane hg room)
    · obtain ⟨z,hz⟩ := h
      have read := expand_free_lane_read (entries := entries) (desc := desc) hg room pp lp supplied
        (live_base_fits N cell edgeID portID place supplied counts) l mem data z tail
      dsimp only at read
      rw [hz,addr] at read
      exact read order
    · have read := expand_unused_lane (desc := desc) N cell edgeID portID rows hg room pp lp place supplied
        counts privateAfter data tail a h
      dsimp only at read
      rw [addr] at read
      have b := endData_group N cell edgeID portID place bank ends a
      change (data) (laneAddress lp a).1 (laneAddress lp a).2 = (bank) a.1 a.2 at b
      rw [addr] at b
      have zero : (bank) a.1 a.2 = false := Function.extend_apply' _ _ _ h
      exact (read order).trans (congrArg some (b.trans zero).symm)

include rows place counts privateAfter in
/-- Exact payload seen by the private field evaluator after sparse decoding,
including its original full report tail. -/
theorem expand_endSupply (c : Fin C) (tail : List Bool)
    (order : Ordered (supplied c.val) 0 (spans quads data c.val)) :
    expand (supplied c.val) tail 0 (spans quads data c.val) =
      List.ofFn (Placement.endSupply N cell c edgeID portID bank ends) ++ tail := by
  rw [expand_append_tail]
  apply congrArg (· ++ tail)
  have hn := expand_length [] (spans quads data c.val) order
  simp only [Nat.zero_add,List.length_nil,Nat.add_zero] at hn
  replace hn := hn.trans (counts c)
  apply List.ext_getElem (by simpa only [List.length_ofFn] using hn)
  intro i hi hbound
  let j : Fin (suppliedSize N cell c) := ⟨i,hi.trans_eq hn⟩
  have h := expand_endSupply_bit (desc := desc) N cell edgeID portID rows hg room pp lp supplied place
    counts privateAfter input ends c [] j order
  exact (Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h)).trans (List.getElem_ofFn ..).symm

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end
