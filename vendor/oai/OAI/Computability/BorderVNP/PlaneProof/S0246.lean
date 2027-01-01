module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0097
public import OAI.Computability.BorderVNP.PlaneProof.S0238
public import OAI.Computability.BorderVNP.PlaneProof.S0129
public import OAI.Computability.BorderVNP.PlaneProof.S0194
public import OAI.Computability.BorderVNP.PlaneProof.S0158
public import OAI.Computability.BorderVNP.PlaneProof.S0070
public import OAI.Computability.BorderVNP.PlaneProof.S0239
public import OAI.Computability.BorderVNP.PlaneProof.S0224
public import OAI.Computability.BorderVNP.PlaneProof.S0168
public import OAI.Computability.BorderVNP.PlaneProof.S0150
public import OAI.Computability.BorderVNP.PlaneProof.S0157

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalRoutedTallies

/-! # Parameter rows by current physical owner and cube lookup rows by actual table ID

The binary use slots of the substituted polynomial are indexed by their original
batch. The same slots are processed in RAM by the present owner of their current
host cell. Summing the physical natural-number rows reindexes every slot once.
The scalar rows are already indexed by physical ownership in the mathematical tally.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries
open scoped BigOperators Classical

set_option synthInstance.maxSize 768

variable {n d blocks b h K s D B T H U : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
variable (tags : N.Tables (Entry (Fin H) (Fin U))) (x : Ports bits)
variable (pos : Packet n d blocks → TableEntry n b h K s → Fin U)
variable (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
variable (label : Cell → Label (n+1) d) (team : Fin d → Fin T)
variable (a : Path N cell n d blocks b h K s)

/-- Current processor team that reads the use bit of one weighted unary occurrence. -/
def routedPowerOwner (i : PowerSlot (Fin T) (Fin H) B) : Fin T :=
  pathOwner label team a (.inl (words.site i))

/-- Increment of a natural parameter subtotal from this actual original power slot. -/
noncomputable def routedPower (i : PowerSlot (Fin T) (Fin H) B) (p : Fin H) : ℕ :=
  slotPower i (words.localUse (pathEdges slot a) (fun _ j => x j.val) i.1 i.2.1 i.2.2) p

/-- The owner's parameter subtotal is a natural sum over the occurrences in its
current host cells, including repeated powers with the same parameter and place. -/
noncomputable def routedParameterRow (t : Fin T) (p : Fin H) : ℕ :=
  ∑ i : {i : PowerSlot (Fin T) (Fin H) B // routedPowerOwner tags words label team a i = t},
    routedPower slot tags x words a i.val p

omit [Fintype Cell] in
/-- All parameter rows together recover the exponent of the original batch-indexed
tally. Several batches' powers at a given place can have the same physical owner. -/
theorem sum_routedParameterRow (p : Fin H) :
    (∑ t, routedParameterRow slot tags x words label team a t p) =
      (pathTally slot tags x pos words label team a).exponents p := by
  unfold routedParameterRow
  rw [Fintype.sum_fiberwise (routedPowerOwner tags words label team a) (fun i => routedPower slot tags x words a i p)]
  simp only [PowerSlot,Fintype.sum_prod_type,routedPower,slotPower,Finsupp.single_apply,
    pathTally,PowerWords.localTally,Diagonal.Tally.exponents,Diagonal.batchExponent,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : q = p
  · subst q; simp
  · simp [hq]

/-- ID of the selected scalar entry computed by the physical packet lookup, using
the actual selector, vertex, demand-end words and supply-edge assignment. -/
def pathPacketID (pv : Packet n d blocks × Vertex (n+1)) : Fin U :=
  pos pv.1 (Cube.Tally.packetEntry D b s (a.2.2.2.1 pv.1) pv.2 (a.2.2.1 pv.1) (a.2.2.2.2 pv.1))

omit [Fintype Cell] [DecidableEq Cell] in
/-- The packet contribution in a mathematical physical path uses exactly the ID
read by the native packet lookup, even when its field value is zero. -/
theorem pathExtra_eq_lookup (pv : Packet n d blocks × Vertex (n+1)) :
    pathExtra (Param := Fin H) pos a pv = gadget (pathPacketID pos a pv) := rfl

/-- Rewriting a sum over a routed owner fiber as a masked sum on the full
finite population preserves each occurrence, including ties in the owner map. -/
theorem sum_owner_fiber {A I : Type*} [Fintype A] [DecidableEq I]
    (owner : A → I) (t : I) (f : A → ℕ) :
    (∑ i : {i : A // owner i = t}, f i.val) = ∑ i, if owner i = t then f i else 0 := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i => owner i = t)) (by simp) f,
    Finset.sum_filter]

/-- The owner of all original site factors placed in this actual host cell. -/
def pathCellOwner (c : Cell) : Fin T :=
  team (label c (chosen b s a.2.2.2.1))

/-- The original site-tag multiplicities in a single host cell, without the additional
cube factors. This is the count the cell macro verifies before the outer tally reads it. -/
noncomputable def pathCellCounts (c : Cell) (g : Fin U) : ℕ :=
  ∑ v : {v : N.Site // cell v = c},
    (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g

/-- The mathematical gadget row is the sum of the routed host-cell counts and one
actual lookup ID from each routed cube vertex. This formula includes field-zero entries. -/
theorem pathTally_counts_eq_cells_packets (t : Fin T) (g : Fin U) :
    (pathTally slot tags x pos words label team a).counts t g =
      (∑ c : {c : Cell // pathCellOwner label team a c = t}, pathCellCounts slot tags x a c.val g) +
      ∑ pv : {pv : Packet n d blocks × Vertex (n+1) // pathOwner label team a (.inr pv) = t},
        if pathPacketID pos a pv.val = g then 1 else 0 := by
  let siteCount (v : N.Site) := (counters (tags v (pathEdges slot a v) (fun p => x p.val))).2 g
  have sites : (∑ c : {c : Cell // pathCellOwner label team a c = t}, pathCellCounts slot tags x a c.val g) =
      ∑ v : N.Site, if pathCellOwner label team a (cell v) = t then siteCount v else 0 := by
    rw [sum_owner_fiber (pathCellOwner label team a) t (fun c => pathCellCounts slot tags x a c g),
      ←Fintype.sum_fiberwise cell (fun v => if pathCellOwner label team a (cell v) = t then siteCount v else 0)]
    apply Finset.sum_congr rfl
    intro c _
    have same (v : {v : N.Site // cell v = c}) : cell v.val = c := v.property
    by_cases hc : pathCellOwner label team a c = t
    · simp only [hc,ite_true,pathCellCounts,same,siteCount]
    · simp [hc,same]
  rw [sites,sum_owner_fiber (fun pv => pathOwner label team a (.inr pv)) t
    (fun pv => if pathPacketID pos a pv = g then 1 else 0)]
  simp only [pathTally,PowerWords.localTally]
  let W (v : N.Site ⊕ (Packet n d blocks × Vertex (n+1))) :=
    (counters (v.elim (fun z => tags z (pathEdges slot a z) (fun p => x p.val)) (pathExtra pos a))).2 g
  have forget (enum : Fintype {v // pathOwner label team a v = t}) :
      (∑ v ∈ @Finset.univ _ enum, W v.val) = ∑ v, if pathOwner label team a v = t then W v else 0 := by
    have eq := sum_owner_fiber (pathOwner label team a) t W
    exact (Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim enum _)) (fun _ _ => rfl)).trans eq
  refine (forget _).trans ?_
  rw [Fintype.sum_sum_type]
  apply congrArg₂ (·+·) rfl
  apply Finset.sum_congr rfl
  intro pv _
  simp [W,pathExtra_eq_lookup,gadget,Finsupp.single_apply]

/-- Natural rows used by the RAM subtotal broadcast: the original unary choices
grouped by their current owners, followed by all host and cube gadget counts. -/
noncomputable def physicalRow (t : Fin T) : Fin (H+U) → ℕ :=
  Fin.append (routedParameterRow slot tags x words label team a t)
    ((pathTally slot tags x pos words label team a).counts t)

omit [Fintype Cell] in
/-- The summed natural subtotal words from all physical teams are the parameter
exponents and scalar counts used by the residue entry computation. -/
theorem sum_physicalRow (j : Fin (H+U)) :
    (∑ t, physicalRow slot tags x pos words label team a t j) =
      ∑ t, DiagonalTallyRAM.tallyRow (pathTally slot tags x pos words label team a) t j := by
  refine Fin.addCases ?_ ?_ j
  · intro p
    simp only [physicalRow,Fin.append_left]
    exact (sum_routedParameterRow slot tags x pos words label team a p).trans
      (DiagonalTallyRAM.tallyRow_parameter _ _).symm
  · intro g
    simp only [physicalRow,Fin.append_right,DiagonalTallyRAM.tallyRow]

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteIncidentLoad

/-! # Charging the complete physical exterior incidence to the native team limit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical RoutingISA Finset Filter VPVNP.BurstRAM

variable {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
variable {a blocks b K h : ℕ} {decl : LengthDeclaration a l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (a+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}

/-- Every shared width and every delivery into a group's cell is charged in full
to the actual team holding that group. The raw-wire contribution of the schedule
can only increase its stored load. -/
theorem charge_le_stored (sched : GroupWeights.ScheduleResult l teams orig assigned)
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (group : Fin l.groups → Fin (teams.r+1)) (owners : ∀ x : Fin l.groups, assigned (teams.owners+x.val) = (group x).val)
    (team : Fin (teams.r+1)) :
    1000000*(∑ x : Fin l.groups, if group x = team then
      SharedRows.incident blocks K h decl x + incomingWidth label recv width decl.1 x else 0) ≤
      assigned (teams.totals+team.val) := by
  rw [Finset.mul_sum,TeamRowClock.stored_team_eq sched team]
  apply Finset.sum_le_sum
  intro x _
  simp only [owners,Fin.val_inj,sched.weights x.val x.isLt,image.weight_eq,GroupWeights.incidentWidth_eq_strict]
  by_cases e : group x = team <;> simp [e,TeamNative.scaledWeight]

/-- A passing native per-team limit bounds the sum of real incident shared and
incoming widths in ordinary (unscaled) bits, with the advertised integer rounding. -/
theorem charge_le_teamLimit (sched : GroupWeights.ScheduleResult l teams orig assigned)
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (group : Fin l.groups → Fin (teams.r+1)) (owners : ∀ x : Fin l.groups, assigned (teams.owners+x.val) = (group x).val)
    (team : Fin (teams.r+1)) (X : ℕ) (cap : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256) :
    (∑ x : Fin l.groups, if group x = team then
      SharedRows.incident blocks K h decl x + incomingWidth label recv width decl.1 x else 0) ≤ X/256 := by
  have charged := charge_le_stored sched image group owners team
  have lim := (TeamBudget.Layout.le_teamLimit ⟨teams.r+1,X,teams.totals⟩ _).mpr cap
  change assigned (teams.totals+team.val) ≤ 1000000*X/256 at lim
  omega

/-- A public ordering of the emitted data records preserves their full incoming
symbol sum, even when a delivery is split across processor boundaries. -/
theorem incoming_compact {A : Type*} [Fintype A] {n d : ℕ} {C : Type*}
    (data : List Packing.Directory.Row) (order : Fin data.length ≃ A) (label : C → Label (n+1) d)
    (recv : A → C) (width : A → ℕ) (sizes : ∀ j : Fin data.length, data[j.val].width = width (order j))
    (i : Fin (n+1)) (s : Fin d) :
    (∑ j : Fin data.length, if label (recv (order j)) i = s then data[j.val].width else 0) =
      incomingWidth label recv width i s := by
  simp_rw [sizes]
  exact order.sum_comp (fun x => if label (recv x) i = s then width x else 0)

/-- Capacity estimate for one length at the manuscript's rounded literal and link scales. -/
def FitsLinksAt (α ξ : ℝ) (n : ℕ) : Prop :=
    ∀ (tab : TableLayout) (row : ℕ → TableRow),
      (∀ i < tab.count, (row i).first < tab.teams ∧ (row i).second < tab.teams) →
      ∀ (hR : 2 < tab.teams) (f : BroadcastFrame), 1 ≤ f.processors →
      (tab.teams : ℝ) ≤ (n : ℝ)^(2*α) → (f.header : ℝ) ≤ f.processors*(n : ℝ)^(24/25 : ℝ) →
      f.link = TeamScales.link ξ tab.teams n →
      (∀ u : Fin tab.teams, (∑ i ∈ range tab.count, (row i).exteriorWidth u) ≤
        3*(f.processors*TeamScales.literal α n)+TeamScales.exterior ξ f.processors n/256) →
      ∀ u v, f.header + Routing.legLoad hR (tab.widthMatrix row) u v +
        Routing.legLoad hR (tab.widthMatrix row) v u ≤ f.capacity

/-- The paper's literal scale absorbs all three outgoing source fields of a team.
Together with the checked receiving/shared load this gives the actual two-hop
capacity on every unordered team block, uniformly after a single threshold. -/
theorem eventually_leg_capacity_of_incidence {α ξ : ℝ} (hξ : 0 ≤ ξ) (literalGap : ξ < α/3) (gap : ξ+2*α < 1/25) :
    ∀ᶠ n : ℕ in atTop, FitsLinksAt α ξ n := by
  filter_upwards [TeamScales.eventually_literals_le literalGap 768,eventually_table_leg_capacity hξ gap] with n source leg
  intro tab row labels hR f hp ht hh hl bounds
  apply leg tab row labels hR f hp ht hh hl
  intro u
  have bound := bounds u
  have sent := source f.processors
  rw [Nat.mul_assoc] at sent
  omega

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionPlacedData

/-! # Last writers across the combined data and shared symbol-pair layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory Function
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0224 (index_covered destination_key ordered_span)

/-- Every selected shared destination lies in the fitted symbol-pair arena. This is
derived from the two real ordered endpoints of every emitted strict symbol pair. -/
theorem shared_destination_span {w : ℕ} {g : Cube.SharedRows.Layout} {rows : ℕ → Range w}
    (shared : g.LastWriteFields rows)
    (k : ℕ) (after : g.dataCount ≤ k) (doneAt : k < g.dataCount+g.groups.choose 2)
    (team : Word w) (mode : Role) (reg : Reg) (dest : reg ∈ mode.destinations) :
    g.banks ≤ ((rows k).bank team reg).val ∧
      ((rows k).bank team reg).val+(rows k).width.val ≤ g.banks+g.stride*g.groups^2 := by
  obtain ⟨t,ht,s,hs,rfl⟩ := index_covered g after doneAt
  obtain ⟨v,hv,base,_⟩ := destination_key shared team hs ht dest
  rw [base]
  have hi := ordered_span (l := g) hv
  have wid := shared.width t ht s hs
  omega

/-- Each fitted pair bank supplies a fitted word interval for an actual shared role. -/
theorem shared_destination_bounds {w : ℕ} {g : Cube.SharedRows.Layout} {rows : ℕ → Range w}
    (shared : g.LastWriteFields rows) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (k : ℕ) (after : g.dataCount ≤ k) (doneAt : k < g.dataCount+g.groups.choose 2)
    (team : Word w) (mode : Role) (reg : Reg) (dest : reg ∈ mode.destinations) :
    g.banks ≤ ((rows k).bank team reg).val ∧
      ((rows k).bank team reg).val+(rows k).width.val ≤ 2^w := by
  obtain ⟨lo,hi⟩ := shared_destination_span shared k after doneAt team mode reg dest
  exact ⟨lo,hi.trans room⟩

/-- With the packed-cell and pair arenas disjoint, every actual populated data bit is
the final physical store at its assigned consumer slot. Both writer images may be
obtained from the native programs via `DataColumns.of_writers` and
`Cube.SharedRows.Layout.LastWriteFields.of_scheduled`. -/
theorem placed_data_lastWrite_disjoint {w : ℕ} {rows : ℕ → Range w} {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns rows d pp lp owner origin stride)
    {g : Cube.SharedRows.Layout} (shared : g.LastWriteFields rows)
    (count : (d.directory pp lp).length = g.dataCount)
    (disjoint : origin+cells*stride ≤ g.banks ∨ g.banks+g.stride*g.groups^2 ≤ origin)
    (dataRoom : origin+cells*stride ≤ 2^w) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (i : Fin (d.directory pp lp).length) (j : Fin (d.directory pp lp)[i.val].width) :
    LastWrite rows (rows i).teamB (g.dataCount+g.groups.choose 2) i.val
      (if (rows i).teamA = (rows i).teamB then .dataHere else .receiveB) j.val
      (d.deliveredAt pp lp origin stride ⟨i,j⟩) := by
  apply data_lastWrite_disjoint placement bound origin stride room hw dataRoom cols _ (by omega)
  intro k hk hke mode _ reg hreg
  obtain ⟨lo,hi⟩ := shared_destination_span shared k (by rwa [← count]) hke (rows i).teamB mode reg hreg
  exact ⟨disjoint.elim (fun h => Or.inl (h.trans lo)) (fun h => Or.inr (hi.trans h)),hi.trans capacity⟩

/-- Data-first specialization of the two-order last-writer result. -/
theorem placed_data_lastWrite {w : ℕ} {rows : ℕ → Range w} {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns rows d pp lp owner origin stride)
    {g : Cube.SharedRows.Layout} (shared : g.LastWriteFields rows)
    (count : (d.directory pp lp).length = g.dataCount)
    (disjoint : origin+cells*stride ≤ g.banks) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (i : Fin (d.directory pp lp).length) (j : Fin (d.directory pp lp)[i.val].width) :
    LastWrite rows (rows i).teamB (g.dataCount+g.groups.choose 2) i.val
      (if (rows i).teamA = (rows i).teamB then .dataHere else .receiveB) j.val
      (d.deliveredAt pp lp origin stride ⟨i,j⟩) :=
  placed_data_lastWrite_disjoint placement bound origin stride room hw cols shared count (Or.inl disjoint)
    (by omega) capacity i j

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorStatic

/-! # The fetched field factors of a single-routine evaluator stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA FieldProcessor TeamRAM

variable {w m g : ℕ} {Q Γ : Type} {F : Type*} [Field F]

/-- The field factor of one native event when all private instructions in the
stage call the indicated routine. Every ordinary event retains its own sign. -/
noncomputable def atID (j : Macro) (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : Returns Q Γ F m 8)
    (fuel : ℕ) (e : TeamRAM.Event w) : F :=
  if burst e then (returned (lib j) (ret j) fuel e).getD 0 else (e.sign.value : F)

/-- Read every native field factor from the true routine, whose identity is
verified from the actual compiled control flow of the stage. -/
theorem weight_atID (j : Macro) (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : Returns Q Γ F m 8)
    (fuel : ℕ) {c s mem es z mz} (run : Runs pub (TeamSiteEvents.macros lib fuel) c s mem es z mz)
    (only : ∀ i, uses i c = true → i=j) :
    weight pub lib ret fuel c s es = (es.map (atID j lib ret fuel)).prod := by
  obtain ⟨xs,hx⟩ := spelling run
  have own := hx.linked c (label c) 0 c.slots (selfContains c)
  rw [show label c 0 = 0 by ext; simp [label]] at own
  have h := DiagonalResidueRAM.at_last run
  have agree := trace_bursts h
  have events := trace_events h
  rw [own] at agree events
  rw [weight,trace_value lib ret fuel h,own,← events,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  rintro ⟨id,e⟩ he
  have hb := agree _ he
  cases id with
  | none =>
    change false = burst e at hb
    simp [atID,value,hb.symm]
  | some i =>
    have id := only i (hx.ids i e he)
    change true = burst e at hb
    simp [atID,value,id,hb.symm]

/-- When all ordinary operations are positive, the product is the product of the
true private returns, including private calls with zero input words. -/
theorem positive_weight (j : Macro) (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
    (ret : Returns Q Γ F m 8) (fuel : ℕ) {c s mem es z mz}
    (run : Runs pub (TeamSiteEvents.macros lib fuel) c s mem es z mz)
    (only : ∀ i, uses i c = true → i=j) (clean : ∀ e ∈ es, e.sign = .plus) :
    weight pub lib ret fuel c s es = ((es.filter burst).map (fun e => (returned (lib j) (ret j) fuel e).getD 0)).prod := by
  rw [weight_atID j pub lib ret fuel run only]
  clear run only
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hp := clean e List.mem_cons_self
    have rest := ih (fun v hv => clean v (List.mem_cons_of_mem _ hv))
    cases hb : burst e <;> simp [hb,atID,hp,Sign.value,rest]

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorHistories

/-! # Native histories after a deterministic field-valued continuation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamRAM TeamContraction FieldProcessor
open scoped BigOperators Classical

variable {w m g : ℕ} {Q Γ : Type} {F : Type*} [Field F]
variable (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : Returns Q Γ F m 8) (fuel : ℕ)

private theorem within_join {ct cs len clock : ℕ} {es fs : List (TeamRAM.Event w)}
    (left : Within ct len clock es) (right : Within cs len clock fs) : Within (ct+cs) len clock (es++fs) :=
  ⟨(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add left.cost right.cost),
    fun e he => (List.mem_append.mp he).elim (left.length e) (right.length e),
    fun e he => (List.mem_append.mp he).elim (left.choices e) (right.choices e)⟩

/-- A source-level validator can have many different private paths, including no
successful path at all. Its common real post-state allows one native scalar continuation
for every path. The full charged histories and the entire field-valued sum are preserved. -/
theorem continue_histories (a b : Code) (s : Bank w) (mem : Memory w)
    (old : Finset (List (TeamRAM.Event w))) (ct cs len clock : ℕ) (factor : F)
    (admit : ∀ es, es ∈ old ↔ ∃ t mt, Runs pub (TeamSiteEvents.macros lib fuel) a s mem es t mt)
    (budget : ∀ es ∈ old, Within ct len clock es)
    (same : ∀ {es t mt fs z mz}, Runs pub (TeamSiteEvents.macros lib fuel) a s mem es t mt →
      Runs pub (TeamSiteEvents.macros lib fuel) a s mem fs z mz → t=z ∧ mt=mz)
    (suffix : ∀ {es t mt}, Runs pub (TeamSiteEvents.macros lib fuel) a s mem es t mt →
      ∃ fs z mz, Runs pub (TeamSiteEvents.macros lib fuel) b t mt fs z mz ∧ Within cs len clock fs ∧
        weight pub lib ret fuel b t fs = factor ∧
        ∀ gs v mv, Runs pub (TeamSiteEvents.macros lib fuel) b t mt gs v mv → gs=fs) :
    ∃ paths : Finset (List (TeamRAM.Event w)),
      (∀ es, es ∈ paths ↔ ∃ t mt, Runs pub (TeamSiteEvents.macros lib fuel) (.seq a b) s mem es t mt) ∧
      (∀ es ∈ paths, Within (ct+cs) len clock es) ∧
      (∑ es ∈ paths, weight pub lib ret fuel (.seq a b) s es) = (∑ es ∈ old, weight pub lib ret fuel a s es) * factor := by
  by_cases nonempty : old.Nonempty
  · obtain ⟨es,he⟩ := nonempty
    obtain ⟨t,mt,first⟩ := (admit es).mp he
    obtain ⟨fs,z,mz,last,bound,value,only⟩ := suffix first
    let append : List (TeamRAM.Event w) ↪ List (TeamRAM.Event w) := ⟨(· ++ fs),fun _ _ h => List.append_cancel_right h⟩
    refine ⟨old.map append,?_,?_,?_⟩
    · intro ys
      constructor
      · intro hy
        obtain ⟨xs,hx,rfl⟩ := Finset.mem_map.mp hy
        obtain ⟨u,mu,prior⟩ := (admit xs).mp hx
        obtain ⟨rfl,rfl⟩ := same first prior
        exact ⟨_,_,prior.seq last⟩
      · rintro ⟨v,mv,path⟩
        obtain ⟨u,mu,xs,gs,rfl,prior,tail⟩ := Runs.seq_iff.mp path
        obtain ⟨rfl,rfl⟩ := same first prior
        obtain rfl := only gs v mv tail
        exact Finset.mem_map.mpr ⟨xs,(admit xs).mpr ⟨_,_,prior⟩,rfl⟩
    · intro ys hy
      obtain ⟨xs,hx,rfl⟩ := Finset.mem_map.mp hy
      exact within_join (budget xs hx) bound
    · rw [Finset.sum_map,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro xs hx
      obtain ⟨u,mu,prior⟩ := (admit xs).mp hx
      obtain ⟨rfl,rfl⟩ := same first prior
      exact (weight_seq pub lib ret fuel prior last).trans (congrArg (weight pub lib ret fuel a s xs * ·) value)
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp nonempty
    refine ⟨∅,?_,by simp,by simp⟩
    intro es
    simp only [Finset.notMem_empty, false_iff,not_exists]
    intro t mt run
    obtain ⟨u,mu,xs,_,_,prior,_⟩ := Runs.seq_iff.mp run
    exact Finset.notMem_empty xs ((admit xs).mpr ⟨u,mu,prior⟩)

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeBudget

/-! # The finite evaluator's capacity guard for its selected cube

The cube used by the field evaluator supplies the physical cut inequality for
every passing selector assignment. That inequality controls the actual team
weights written by its own verified grouping schedule.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.FixedCube

open Cube Cube.Physical Cube.GroupWeights VPVNP TeamScales Filter
open scoped BigOperators

universe u v

variable {F : Type u} [Field F] (cube : FixedCube F)

/-- The dimension encoded as a power of two has exactly the scale used by the
physical minimum-cut and group-weight estimates. -/
theorem scale_sqrt : 100*(2/Real.sqrt (cube.pred+1)+cube.tolerance) < 1/10^6 := by
  have dim : (cube.pred : ℝ)+1=(2 : ℝ)^cube.power := by exact_mod_cast cube.dimension
  rw [dim,Real.sqrt_eq_rpow,div_eq_mul_inv,← Real.rpow_neg (by positivity),
    show -(1/(2:ℝ)) = -1/2 by ring]
  exact cube.scale

/-- At every sufficiently large length the actual native capacity guard passes
on the physical schedule of this same fixed cube and its true declaration. -/
theorem eventually_budget_passes {α ξ : ℝ} (hα : 0 < α) (hξ : ξ < α/3)
    (hgap : 8*α*(cube.pred+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (r : ℕ) (l : Layout) (teams : TeamNative.Layout) (blocks : ℕ)
      (orig mem : ℕ → ℕ) (A : Type v) [Fintype A] (D : LengthDeclaration cube.pred l.groups)
      (select : Packet cube.pred l.groups blocks → Selector cube.pred cube.copies cube.h)
      (label : Fin l.cells → Label (cube.pred+1) l.groups) (recv : A → Fin l.cells) (w : A → ℕ),
      1 ≤ r → (teams.r+1 : ℝ) ≤ (k : ℝ)^(2*α) → l.groups = alphabet α k →
      blocks = blocksFor (exterior ξ r k*(teams.r+1) : ℕ) (cube.h*cube.b) (l.groups^(cube.pred+1)) →
      ScheduleResult l teams orig mem → PhysicalImage l orig blocks cube.b cube.copies cube.h D label recv w →
      passesLengths cube.b cube.width select D →
      (∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits w => recv j.1) u) label ≤
        4*((exterior ξ r k*(teams.r+1) : ℕ) : ℝ)/((l.groups^(cube.pred+1) : ℕ) : ℝ)) →
      (∑ a, w a) ≤ 3*(teams.r+1)*r*literal α k →
      (⟨teams.r+1,exterior ξ r k,teams.totals⟩ : TeamBudget.Layout).Passes mem := by
  let M := cube.h*cube.width+MotifWidths.selectorBits cube.copies (Fintype.card (Edge (cube.pred+1))) cube.h+1
  have gap : 8*α*((cube.pred+1 : ℕ) : ℝ) < 1-ξ := by simpa only [Nat.cast_add,Nat.cast_one] using hgap
  filter_upwards [eventually_group_charge_room hα hξ (cube.pred+1) (cube.h*cube.b) M cube.block_pos gap,
    eventually_ge_atTop 1] with k room hk
  intro r l teams blocks orig mem A _ D select label recv w hr hR groups blockCount result image pass balanced data
  obtain ⟨small,localCap,pad,dataCap⟩ := room r (teams.r+1) hr (by omega) (by exact_mod_cast hR)
  rw [← groups] at small localCap pad
  rw [← blockCount] at pad
  have hd : 0 < l.groups := groups ▸ Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hk) _)
  have mult : M ≤ M*(2^cube.pred*(cube.h*cube.b)) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) cube.block_pos)
  exact result.passes_of_physical image _ (result.team_le_exterior_of_cut image cube.width select pass
    (exterior ξ r k) M (Nat.succ_pos _) hd cube.tolerance cube.scale_sqrt
    ((Nat.le_succ _).trans mult) (cube.cost _ _ hd select) balanced
    (by simpa only [Nat.cast_add,Nat.cast_one] using small) localCap pad (dataCap _ data))

end Diagonal.FixedCube

end BorderVNP
end Computability
end OAI

end
