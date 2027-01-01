module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0391
public import OAI.Computability.BorderVNP.PlaneProof.S0396
public import OAI.Computability.BorderVNP.PlaneProof.S0386
public import OAI.Computability.BorderVNP.PlaneProof.S0166
public import OAI.Computability.BorderVNP.PlaneProof.S0395
public import OAI.Computability.BorderVNP.PlaneProof.S0363
public import OAI.Computability.BorderVNP.PlaneProof.S0392
public import OAI.Computability.BorderVNP.PlaneProof.S0358
public import OAI.Computability.BorderVNP.PlaneProof.S0368
public import OAI.Computability.BorderVNP.PlaneProof.S0319

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalEnrichedPacketGeometry

/-! # The sewn packet geometry precedes the literal tails of its actual wiring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 6000 in
/-- The packet placement and all retained row coordinates depend only on the
fixed tape dimensions. Every later literal array uses that same sewn network. -/
theorem network_prewired (q : (packHistory bottom M.epoch T).Index) :
    network (pins:=pins) (regs:=regs) (rw:=rw) (ec:=ec) (width:=width)
      (axes:=axes) (gridDepth:=gridDepth) p fit position free count M bottom installed q =
      enrichedSewnLayout (tapeTemplate (R:=R) (r:=r) (regs:=regs) (w:=rw) (e:=ec) (width:=width)
        (k:=k) (a:=a) (link:=link) p fit pins) axes gridDepth order position count M bottom installed q := rfl

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockFiniteIncidence

/-! # Endpoint widths in the finite field processor's actual routing scan

The native scan consumes even a co-located row. A data row can be charged to
its sender's literal allocation or its receiving group. Each shared row can be
charged to the owning group of an incident symbol.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.RouteRecords Transmission TeamContraction Finset Packing.Directory
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0379 (atOrdinal)

/-- Number of data or shared bits processed by a team in one scheduled row. -/
def endpointWidth (r : TableRow) (team : ℕ) := if r.first=team ∨ r.second=team then r.width else 0

set_option maxHeartbeats 900000 in
theorem endpointWidths_le {n q R : ℕ} (data : List Row) (owner : ℕ → Fin (R+1)) (blocks K h : ℕ)
    (D : LengthDeclaration n q) (group : Fin q → Fin (R+1)) (recv : Fin data.length → Fin q)
    (matchOwner : ∀ i : Fin data.length, owner data[i.val].cell=group (recv i)) (u : Fin (R+1)) :
    (∑ i ∈ range (data.length+q.choose 2), endpointWidth (combinedRow data owner blocks K h D group i) u.val) ≤
      (data.map (fun r => if r.team=u.val then r.width else 0)).sum +
      ∑ x : Fin q, if group x=u then SharedRows.incident blocks K h D x+
        (∑ j : Fin data.length, if recv j=x then data[j.val].width else 0) else 0 := by
  let sent (j : Fin data.length) := if data[j.val].team=u.val then data[j.val].width else 0
  let received (j : Fin data.length) (x : Fin q) := if group x=u ∧ recv j=x then data[j.val].width else 0
  let shared (p : Symbols q) (x : Fin q) := if group x=u ∧ (x=p.val.1 ∨ x=p.val.2) then SharedRows.reserved blocks K h D p else 0
  have d (j : Fin data.length) : endpointWidth (dataRow owner data[j.val]) u.val ≤ sent j + ∑ x, received j x := by
    by_cases outgoing : data[j.val].team=u.val
    · simp [endpointWidth,dataRow,sent,outgoing]
    · by_cases incoming : group (recv j)=u
      · have here := single_le_sum (f:=received j) (fun _ _ => Nat.zero_le _) (mem_univ (recv j))
        simpa only [endpointWidth,dataRow,matchOwner,incoming,or_true,ite_true,sent,ite_eq_right outgoing,
          Nat.zero_add,received,true_and] using here
      · simp [endpointWidth,dataRow,matchOwner,Fin.val_inj,outgoing,incoming]
  have sh (p : Symbols q) : endpointWidth (sharedRow blocks K h D group p) u.val ≤ ∑ x, shared p x := by
    by_cases first : group p.val.1=u
    · have here := single_le_sum (f:=shared p) (fun _ _ => Nat.zero_le _) (mem_univ p.val.1)
      simpa [endpointWidth,sharedRow,first,shared] using here
    · by_cases second : group p.val.2=u
      · have here := single_le_sum (f:=shared p) (fun _ _ => Nat.zero_le _) (mem_univ p.val.2)
        simpa [endpointWidth,sharedRow,second,shared] using here
      · simp [endpointWidth,sharedRow,Fin.val_inj,first,second]
  let f (e : Fin data.length ⊕ Symbols q) := endpointWidth (e.elim (fun j => dataRow owner data[j.val]) (sharedRow blocks K h D group)) u.val
  have sends : (∑ j, sent j)=(data.map (fun r => if r.team=u.val then r.width else 0)).sum := by
    conv_rhs => rw [←List.ofFn_get data,List.map_ofFn,List.sum_ofFn]
    rfl
  rw [←Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ e, f e := ((ordinal data.length q).sum_comp _).symm.trans (sum_congr rfl (fun e _ =>
      congrArg (fun r => endpointWidth r u.val) (atOrdinal ..)))
    _ = _ := Fintype.sum_sum_type f
    _ ≤ (∑ j, (sent j+∑ x, received j x))+(∑ p, ∑ x, shared p x) :=
      Nat.add_le_add (sum_le_sum (fun j _ => d j)) (sum_le_sum (fun p _ => sh p))
    _ = _ := by
      rw [sum_add_distrib,sends,sum_comm (f:=received),sum_comm (f:=shared),Nat.add_assoc,←sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro x _
      by_cases own : group x=u <;> simp [shared,received,own,SharedRows.incident,Nat.add_comm]

/-- The genuine public routing table fits this team's outgoing literal quota
plus the shared and incoming volume allowed by the physical group budget. -/
theorem scheduled_endpointWidths {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}
    (schedule : GroupWeights.ScheduleResult l teams orig assigned)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv width)
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (order : Fin (dir.directory pp lp).length ≃ A)
    (sizes : ∀ j : Fin (dir.directory pp lp).length, (dir.directory pp lp)[j.val].width=width (order j))
    (owner : ℕ → Fin (teams.r+1)) (group : Fin l.groups → Fin (teams.r+1))
    (cells : ∀ j : Fin (dir.directory pp lp).length, owner (dir.directory pp lp)[j.val].cell=group (label (recv (order j)) D.1))
    (owners : ∀ x : Fin l.groups, assigned (teams.owners+x.val)=(group x).val)
    (procs : 0<dir.processors) (fields : 0<dir.fields) (block : 0<dir.block) (X : ℕ) (u : Fin (teams.r+1))
    (cap : TeamNative.unscale (assigned (teams.totals+u.val)) ≤ (X:ℚ)/256) :
    let data := dir.directory pp lp
    (∑ i ∈ range (data.length+l.groups.choose 2), endpointWidth (combinedRow data owner blocks K h D group i) u.val) ≤
      (dir.fields+1)*(dir.processors*dir.literal)+X/256 := by
  intro data
  apply (endpointWidths_le data owner blocks K h D group (fun j => label (recv (order j)) D.1) cells u).trans
  apply Nat.add_le_add (dir.populated_outgoing pp lp u.val procs fields block)
  simp_rw [incoming_compact data order label recv width sizes D.1]
  exact charge_le_teamLimit schedule image group owners u X cap

/-- Read back both endpoint numbers and the width of each row from the
concrete scheduler postimage passed to the finite transmission loop. -/
theorem returned_endpointWidths {R r lit k link inner n w : ℕ} {Edge : Type}
    {G : Wiring R r lit k link inner n Edge} {pin : Fin k → Bool} {ext : Exterior R r link → Bool}
    {L : Routing.WireLayout (R+1) r link} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {owner : ℕ → Fin (R+1)} {origin stride : ℕ} {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins) (u : Fin (R+1)) :
    (∑ i ∈ range f.table.count, ((H u).rows i).incident (H u).team)=
      ∑ i ∈ range f.table.count, endpointWidth (f.row i) u.val := by
  apply sum_congr rfl
  intro i hi
  obtain ⟨_,ha,hb,width,_⟩ := tableRange_fields (f.image u) f.allocated (f.records u) (mem_range.mp hi)
  rw [←f.ranges u] at ha hb width
  simp only [Range.incident,endpointWidth,←Fin.val_inj,(f.bank u).team,ha,hb,width,eq_comm]

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCellKeyDirectory

/-! # Identifying the real natural-numbered packet with an arbitrarily named field cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged.CellKey

open Crossing Packing Packing.Inherited Packing.Inherited.Placement CellSparse
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0363 (padded_lt mem_padded prefix_sum)
open scoped Classical

variable {D ns : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)

private abbrev Resident := {v : N.Site // cell v=c}
private def slot : Resident N cell c ↪ Fin ns := (Function.Embedding.subtype _).trans siteID

private theorem ordered :
    (orderedSites N cell c siteID).Pairwise (fun x y => siteID x.val < siteID y.val) := by
  let id := slot N cell c siteID
  let _ := LinearOrder.lift' id id.injective
  let fin : Fintype (Resident N cell c) := @Subtype.fintype _ (fun v => cell v=c)
    (fun _ => Classical.propDecidable _) N.finiteSite
  exact (Finset.sortedLT_sort (@Finset.univ _ fin)).pairwise

private theorem prefix_total (state : N.Site → Site) (v : Resident N cell c) :
    boxBase N cell c siteID state v.val = ∑ u : Resident N cell c,
      if siteID u.val < siteID v.val then (state u.val).boxes.length else 0 := by
  let xs := orderedSites N cell c siteID
  rw [boxBase,dite_eq_left v.property,List.length_flatMap]
  have whole : xs.toFinset=Finset.univ := by ext u; simp [xs,orderedSites]
  exact prefix_sum (slot N cell c siteID) xs (Finset.sort_nodup _ _) whole (ordered N cell c siteID)
    (fun u => (state u.val).boxes.length) v (by simp [xs,orderedSites])

variable (code : C ↪ ℕ) (owner : Fin ns → ℕ) (aligned : ∀ v, owner (siteID v)=code (cell v))

include aligned in
/-- Filtering the padded public table returns the original sites in their actual sparse ID order. -/
theorem ordered_public : (orderedSites N cell c siteID).map Subtype.val = FinalCell.sites siteID owner (code c) := by
  let left := (orderedSites N cell c siteID).map Subtype.val
  have hleft : left.Nodup := (Finset.sort_nodup _ _).map Subtype.val_injective
  have perm : left.Perm (FinalCell.sites siteID owner (code c)) :=
    (List.perm_ext_iff_of_nodup hleft (FinalCell.sites_nodup siteID owner _)).2 (by
      intro v
      rw [mem_padded N (fun v => code (cell v)) (code c) siteID owner aligned v,code.injective.eq_iff]
      constructor
      · rintro h
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
        exact u.property
      · intro h
        exact List.mem_map.mpr ⟨⟨v,h⟩,by simp [orderedSites],rfl⟩)
  let _ := LinearOrder.lift' siteID siteID.injective
  have a : left.Pairwise (· ≤ ·) := List.pairwise_map.mpr ((ordered N cell c siteID).imp (fun h => le_of_lt h))
  have b : (FinalCell.sites siteID owner (code c)).Pairwise (· ≤ ·) := (padded_lt N (code c) siteID owner).imp (fun h => le_of_lt h)
  exact perm.eq_of_pairwise' a b

include aligned in
/-- The true sparse box ordinal computed in the numeric cell equals the original site's box prefix. -/
theorem first_box (state : N.Site → Site) (v : Resident N cell c) :
    boxBase N cell c siteID state v.val=FinalCell.firstBox siteID owner state v.val := by
  let key := fun u => code (cell u)
  let ev : Resident N cell c ≃ Resident N key (code c) :=
    Equiv.subtypeEquivRight (fun _ => code.injective.eq_iff.symm)
  let vn := ev v
  have h := boxBase_public N key (code c) siteID owner aligned state vn
  have both := (prefix_total N key (code c) siteID state vn).symm.trans h
  refine (prefix_total N cell c siteID state v).trans (Eq.trans ?_ both)
  let term (u : N.Site) := if siteID u < siteID v.val then (state u).boxes.length else 0
  convert! Fintype.sum_equiv ev (fun u => term u.val) (fun u => term u.val) (fun _ => rfl) using 1
  exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)

include aligned in
/-- The complete physically numbered field directory equals the merged mathematical packet
at the original named cell. This includes rebased interval records, private box IDs and every report address. -/
theorem packet_directory [Fintype P] {M np : ℕ} (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np)
    (state : N.Site → Site) (reports : List (List ℕ)) :
    Placement.packet N cell c siteID edgeID portID state reports =
      FinalCell.directory owner N (fun v => code (cell v)) siteID edgeID portID state (code c) reports := by
  let xs := orderedSites N cell c siteID
  have order := ordered_public N cell c siteID code owner aligned
  unfold Placement.packet FinalCell.directory mergedSiteDirectory Directory.mergeSites
  rw [←order,List.flatMap_map,List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro v _
  have box := first_box N cell c siteID code owner aligned state v
  rcases v with ⟨v,hv⟩
  subst c
  unfold siteRows FinalCell.binding
  rw [box,binding_key N cell code siteID edgeID portID state v]
  have slab := site N cell code (cell v) siteID state ⟨v,rfl⟩
  exact congrArg (fun a => (state v).placedRows a (FinalCell.firstBox siteID owner state v) ++
    Placement.ties N cell (cell v) siteID edgeID portID state ⟨v,rfl⟩) slab.symm

end FiniteEvaluator.Merged.CellKey

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkCellRoom

/-! # Merged physical address room from the expanded public-program budget -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Epoch Epoch.Round CellAddresses
open scoped Classical

variable {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (programs : Site.Programs N) (cell : N.Site → C) (c : C)

/-- The complete cell address range is bounded by the actual public descriptors and
private expanded work at that cell, including every canonical and staged wire. -/
theorem merged_program_capacity :
    guessedSize N cell c + siteSize N cell c (fun v => (programs v).program.size) + suppliedSize N cell c ≤
      3*localRecords N true programs.bankFields.prior programs.bankFields.payload (fun v => cell v=c) := by
  apply stagedCapacity_le N cell c _ _ _ 2
  intro v
  let data := programs.bankFields
  let one := localRecords N true data.prior data.payload (fun u => u=v)
  have hw : (programs v).program.work ≤ one := by
    apply (Nat.le_add_right _ _ : (programs v).program.work ≤ (programs v).program.expandedLoad).trans
    change data.payload v ≤ one
    simp [one,localRecords,testedWidth,boxCost,recordCost]
    omega
  have hi : (programs v).program.incoming ≤ one := (programs v).size.le.trans
    (wireCapacity_le N id v data.prior data.payload)
  exact (Nat.add_le_add hw hi).trans_eq (two_mul _).symm

/-- Word-fit corollary for the address frame on the selected final cell. -/
theorem merged_program_room {bound w : ℕ}
    (cap : localRecords N true programs.bankFields.prior programs.bankFields.payload (fun v => cell v=c) ≤ bound)
    (fit : 3*bound < 2^w) :
    guessedSize N cell c + siteSize N cell c (fun v => (programs v).program.size) + suppliedSize N cell c < 2^w :=
  (merged_program_capacity N programs cell c).trans_lt ((Nat.mul_le_mul_left 3 cap).trans_lt fit)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankFullSubdivisionEpoch

/-! # Stored one-copy program charge of the actual epoch subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Subdivision PhysicalEpochs Diagonal.ExternalSew PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem full_subdivision_within {D d a m n np : ℕ} {P I K : Type} [fin : Fintype P] (outFin : Fintype P) [Fintype I] [Field K]
    {bits : P → ℕ} {L δ : ℝ} {hδ : 0 < δ} {leaf : PlacedPack D P bits K I d} (s : InitialSites leaf L hδ)
    {input : Pack D P bits K} (route : SiteRoutes input I a L)
    (hd : d = a) (hp : s.pack = input) (hr : HEq s.routes route)
    (old : @Site.Programs D P fin bits input.layout) (oldID : s.pack.layout.Edge ↪ Fin m)
    (newID : (s.pack.layout.subdivide (s.routes.routes δ)).Edge ↪ Fin n) (portID : P ↪ Fin np)
    (ex : Bool) (B : ℕ) (hc : @SiteCap D K P I fin _ bits a L input route (@Site.Programs.fullFields D P fin bits _ old) ex B) :
    let prior := @samePrivatePrograms D P fin bits _ _ (congrArg Pack.layout hp.symm) old
    let next := @subdividePrivatePrograms D m n np P outFin bits s.pack.layout (s.routes.routes δ) oldID newID portID
      (changePrivateInstance s.pack.layout (fin := fin) (fin' := outFin) prior)
    let actual := @samePrivatePrograms D P outFin bits _ _ (congrArg (fun q => q.pack.layout) s.realizes.symm) next
    @RecordsWithin D d P I outFin _ bits K leaf (@Site.Programs.fullFields D P outFin bits _ actual) ex
      (1040*(1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*B) := by
  obtain rfl : outFin = fin := Subsingleton.elim _ _
  subst a
  subst input
  obtain rfl := eq_of_heq hr
  rcases s with ⟨input,r,rfl⟩
  have pos := hc 1
  have shift : 1+(B-1) = B := by omega
  intro prior next actual tile
  let data := Site.Programs.fullFields old
  have geom := (r.initial_tensor_records (h := δ) data.prior data.payload).2 ex (B-1)
    (fun t => Nat.le_sub_of_add_le (by simpa only [Nat.add_comm] using hc t)) tile
  have load := privatePrograms_load_le input.layout (r.routes δ) oldID newID portID old data.prior data.payload
    (fun _ => ⟨le_rfl,le_rfl⟩) ex (fun v => productAddress d (r.physical δ v) = tile)
  rw [shift] at geom
  have scale (k : ℕ) : 1040+1040*k = 1040*(1+k) := by omega
  exact (Nat.add_le_add (by decide : 1 ≤ 1040) load).trans
    ((scale _).le.trans ((Nat.mul_le_mul_left 1040 geom).trans_eq (Nat.mul_assoc ..).symm))

universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T}
    {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

set_option maxHeartbeats 1400000 in
/-- Each tile of the installed subdivision satisfies the full one-copy and expanded bank
cap, measured on this child's actual integral routes and native saved leaf. -/
theorem installedPrivatePrograms_full_within (ex : Bool) (B : ℕ)
    (cap : ∀ i, SiteCap (c i).val.route (old i).fullFields ex B) (i : Fin (fan S)) :
    RecordsWithin (E.view 0 ((E.run c).flat i)) (E.installedPrivatePrograms rows c old i).fullFields ex
      (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B) := by
  let run := E.run c
  let s := run.initialSites i
  let raw := RowTrace.sameRows (congrArg Pack.layout (run.originalPack i).symm) (c i).val.rows
  let new := raw.siteRoutes s.routes S.radius
  have hd := (S.start_level (offset S start t)).trans (levels S deep ht).2.2
  have hr := (run.originalRoutes i).trans (reindexRoutes_heq (levels S deep ht).2.2.symm (c i).val.route)
  exact full_subdivision_within (P := Port (fan S) P t) (fin := portFintype (P := P) (k := fan S) (b := t))
    (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0)) s (c i).val.route hd (run.originalPack i) hr (old i)
    raw.edge new.edge (rows.ports 0) ex B (cap i)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI

end
