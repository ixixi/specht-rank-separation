module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0389
public import OAI.Computability.BorderVNP.PlaneProof.S0246
public import OAI.Computability.BorderVNP.PlaneProof.S0248
public import OAI.Computability.BorderVNP.PlaneProof.S0384
public import OAI.Computability.BorderVNP.PlaneProof.S0351
public import OAI.Computability.BorderVNP.PlaneProof.S0364
public import OAI.Computability.BorderVNP.PlaneProof.S0378
public import OAI.Computability.BorderVNP.PlaneProof.S0387
public import OAI.Computability.BorderVNP.PlaneProof.S0381
public import OAI.Computability.BorderVNP.PlaneProof.S0277
public import OAI.Computability.BorderVNP.PlaneProof.S0254
public import OAI.Computability.BorderVNP.PlaneProof.S0383
public import OAI.Computability.BorderVNP.PlaneProof.S0369
public import OAI.Computability.BorderVNP.PlaneProof.S0206
public import OAI.Computability.BorderVNP.PlaneProof.S0232
public import OAI.Computability.BorderVNP.PlaneProof.S0388

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeRouteIncidentCapacity

/-! # The physical two-hop link capacity at the signed evaluator's routing seam -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical RoutingISA Finset Filter VPVNP.BurstRAM

variable {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
variable {a blocks b K h : ℕ} {decl : LengthDeclaration a l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (a+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}

/-- At any team the real data and shared table has at most its outgoing literal
allocation plus one checked load of incident shared and incoming bits. -/
theorem table_exterior_le (sched : GroupWeights.ScheduleResult l teams orig assigned)
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (order : Fin (dir.directory pp lp).length ≃ A)
    (sizes : ∀ j : Fin (dir.directory pp lp).length, (dir.directory pp lp)[j.val].width = width (order j))
    (owner : ℕ → Fin (teams.r+1)) (group : Fin l.groups → Fin (teams.r+1))
    (cells : ∀ j : Fin (dir.directory pp lp).length, owner (dir.directory pp lp)[j.val].cell = group (label (recv (order j)) decl.1))
    (owners : ∀ x : Fin l.groups, assigned (teams.owners+x.val) = (group x).val)
    (procs : 0 < dir.processors) (fields : 0 < dir.fields) (block : 0 < dir.block)
    (X : ℕ) (team : Fin (teams.r+1)) (cap : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256) :
    let data := dir.directory pp lp
    (∑ i ∈ range (data.length+l.groups.choose 2),
      (combinedRow data owner blocks K h decl group i).exteriorWidth team.val) ≤
      (dir.fields+1)*(dir.processors*dir.literal)+X/256 := by
  intro data
  rw [← Fin.sum_univ_eq_sum_range]
  have bound := incident_le data owner blocks K h decl group (fun j => label (recv (order j)) decl.1) cells team
  apply bound.trans
  apply Nat.add_le_add (dir.populated_outgoing pp lp team.val procs fields block)
  simp_rw [incoming_compact data order label recv width sizes decl.1]
  exact charge_le_teamLimit sched image group owners team X cap

/-- The successful native budget check, the literal source layout and the
rounded link scale furnish the capacity required by every physical scheduler
pair, using the actual published data and strict-row table. -/
theorem capacity_of_budget_return {α ξ : ℝ} {n w : ℕ}
    (calibrated : FitsLinksAt α ξ n) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (regs : Bank w) (m : Memory w) (sched : GroupWeights.ScheduleResult l teams orig (readings m))
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (order : Fin (dir.directory pp lp).length ≃ A)
    (sizes : ∀ j : Fin (dir.directory pp lp).length, (dir.directory pp lp)[j.val].width = width (order j))
    (owner : ℕ → Fin (teams.r+1)) (group : Fin l.groups → Fin (teams.r+1))
    (cells : ∀ j : Fin (dir.directory pp lp).length, owner (dir.directory pp lp)[j.val].cell = group (label (recv (order j)) decl.1))
    (owners : ∀ x : Fin l.groups, readings m (teams.owners+x.val) = (group x).val)
    (tab : TableLayout) (total : tab.count = (dir.directory pp lp).length+l.groups.choose 2)
    (teamCount : teams.r+1 = tab.teams) (hR : 2 < tab.teams) (f : BroadcastFrame)
    (procs : 0 < dir.processors) (fields : 0 < dir.fields) (fields_le : dir.fields ≤ 2) (block : 0 < dir.block)
    (proc_eq : dir.processors = f.processors) (literal : dir.literal ≤ TeamScales.literal α n)
    (teamRoom : (tab.teams : ℝ) ≤ (n:ℝ)^(2*α)) (headerRoom : (f.header : ℝ) ≤ f.processors*(n:ℝ)^(24/25:ℝ))
    (link : f.link = TeamScales.link ξ tab.teams n) :
    let X := TeamScales.exterior ξ f.processors n
    let budget : TeamBudget.Layout := ⟨teams.r+1,X,teams.totals⟩
    let rows := combinedRow (dir.directory pp lp) owner blocks K h decl group
    tab.RowsFit w rows → budget.Fields (readings pub 0) (readings m) → budget.Fits (readings pub 0) w →
    ∀ {es t mt}, Runs pub mac TeamBudget.check regs m es t mt →
      ∀ u v, f.header + Routing.legLoad hR (tab.widthMatrix rows) u v +
        Routing.legLoad hR (tab.widthMatrix rows) v u ≤ f.capacity := by
  intro X budget rows fitted guardFields guardFit es t mt run
  apply calibrated tab rows (fun i hi => (fitted.labels i hi).2) hR f (proc_eq ▸ procs) teamRoom headerRoom link
  intro u
  let j : Fin (teams.r+1) := Fin.cast teamCount.symm u
  have cap := HostScatter.teamCap_of_budget_run pub mac budget regs m guardFields guardFit run j
  have amount := table_exterior_le sched image dir pp lp order sizes owner group cells owners procs fields block X j cap
  have source : (dir.fields+1)*(dir.processors*dir.literal) ≤ 3*(f.processors*TeamScales.literal α n) :=
    Nat.mul_le_mul (by omega) (proc_eq ▸ Nat.mul_le_mul_left dir.processors literal)
  rw [total]
  exact amount.trans (Nat.add_le_add_right source _)

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenOldPorts

/-! # Grouped port pointers on the actual parallel source, before shortening -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Cover Crossing Shortening Shortening.PublicParallel PackedHistoryCircuit.Normalized
open scoped Classical

variable {D k V np lev w : ℕ} {P I K : Type} [Fintype I] {bits : P → ℕ}
    (children : Fin k → PlacedPack D P bits K I lev) (sites : ∀ j,(children j).pack.layout.Site ↪ Fin V)
    (port : P ↪ Fin np) (header : Ports np)

/-- Every original argument occupies its fixed parallel port slot. Its physical
host is the child's host displaced by the full child site rectangle. -/
theorem Ports.raw_parallel (old : ∀ j,header.Reads (children j).pack.layout (sites j) port)
    (width : (PortTable.mk np port header).Widths bits w) :
    (header.parallel k V).Reads (raw children).layout (parallelName sites) (Parallel.portRows k port) := by
  have full := width.parallel k V
  refine ⟨?_,full.live,full.holes⟩
  rintro ⟨j,p⟩
  change (finProdFinEquiv.symm (finProdFinEquiv (j,port p))).1.val*V+
    header.host (finProdFinEquiv.symm (finProdFinEquiv (j,port p))).2 =
      (parallelName sites ⟨j,(children j).pack.layout.attach p⟩).val
  rw [finProdFinEquiv.symm_apply_apply,(old j).attach]
  change _+_ = _+V*j.val
  ac_rfl

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalRecordWordFits

/-! # Operand bounds of the actual signed sewn and relocated records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew
open scoped Classical

variable {D ae ap be bp : ℕ} {A P U Free Cable : Type}
    [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (old : Site.Programs N)

local notation3 (prettyPrint := false) "live" => sewnPrograms N lane B gw freeLane owner aligned oldEdge oldPort edge port old
local notation3 (prettyPrint := false) "read" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port

/-- Public scalar magnitudes of a signed clipped or copied interval are
bounded by the actual staged extent and the predecessor's operands. -/
theorem sewnPrograms_scalarBound (v : N.Site) {bound : ℕ} (prior : (old v).program.ScalarBound bound) :
    (live v).program.ScalarBound (max bound (max 1 (live v).program.size)) := by
  let f := read v ∘ Fin.cast (old v).size
  exact stage_scalarBound (old v).program prior (intervals f) f (intervals_cover f)

end Packing.SewnField

namespace Packing.Inherited.FinalCell

open Crossing CellSparse CellAddresses InheritedBank BankBoxOrdinal
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0332 (off)
open scoped Classical

variable {D s n p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n)
  (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site)

/-- A field bound valid for every record of the final sparse directory. Its
three terms are the actual assignment stack, the global number of boxes
and a bound on the unrelocated local scalars. Arbitrary reported counts do
not affect the set of records. -/
theorem packet_recordFields (ho : ∀ v, owner (siteID v) = cell v)
    (incoming_eq : ∀ v, (state v).incoming = incoming N v)
    {scalar boxes : ℕ} (localFields : ∀ v, (state v).ScalarBound scalar)
    (boxBound : (∑ i, (slots siteID (fun v => (state v).boxes) i).length) ≤ boxes)
    (c : ℕ) (reports : List (List ℕ)) :
    ∀ r ∈ (directory owner N cell siteID edgeID portID state c reports).records,
      Packet.RecordFields r (max (countBase N cell state c) boxes+scalar+1) := by
  intro r hr
  obtain ⟨v,hv,placed⟩ := List.mem_flatMap.mp hr
  have atCell : cell v = c := (ho v).symm.trans (site_owner siteID owner hv)
  rcases List.mem_append.mp placed with hr | ht
  · have start := siteBase_fits N cell (cell v) siteID (fun u => (state u).size) ⟨v,rfl⟩
    have bit : off N cell siteID state v ≤ countBase N cell state c := by
      change off N cell siteID state v+(state v).size ≤ privateBits N cell state (cell v) at start
      change off N cell siteID state v ≤ privateBits N cell state c+_
      rw [atCell] at start
      omega
    have box : firstBox siteID owner state v ≤ boxes := by
      apply le_trans _ boxBound
      unfold firstBox base
      exact Finset.sum_le_sum (fun i _ => by split <;> simp)
    exact ((state v).placed_recordFields (localFields v) _ _ _ hr).mono
      ((Nat.add_le_add_right (max_le_max bit box) scalar).trans (Nat.le_succ _))
  · have wire := Placement.ties_recordFields N cell (cell v) siteID edgeID portID state ⟨v,rfl⟩
      (incoming_eq v) r ht
    change Packet.RecordFields r (countBase N cell state (cell v)+1) at wire
    rw [atCell] at wire
    exact wire.mono (Nat.succ_le_succ ((le_max_left ..).trans (Nat.le_add_right _ _)))

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSeedUseBankPrefix

/-! # An original unary operand only addresses the retained private prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
set_option maxHeartbeats 1100000
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))
/-- Equality on the real deck cells used in the hidden grid assignment. -/
noncomputable local instance appendSourceDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "S₀" => seedSiteCapacity n r q depth
local notation "orig₀" => 3*S₀+incoming (W.seedGrouped position) c
local notation "rows₀" => W.nativeFactors position code siteID edgeID portID c
local notation "body₀" => W.seedStored position code siteID edgeID portID channelID groupID c
local notation "rules₀" => W.routedRules position (sidecarReport code)
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)


/-- The selected wire of every original unary descriptor belongs to the
actual one-copy private grid slice. -/
theorem seedSelectedWire_lt (next : ℕ) (r₀ : Fin (sidecar next rows₀).length) :
    (selectedWires rows₀)[r₀.val]'(by simpa using r₀.isLt) <
      GridBoxes.stride (W.routedFine position) (cell position W.route) c := by
  let fs := rows₀
  let a := (selectedWires fs)[r₀.val]'(by simpa [fs] using r₀.isLt)
  obtain ⟨u,_,hu⟩ := List.mem_map.mp (selected_entry next fs r₀)
  change ruleFactor (W.routedFine position) (cell position W.route) c edgeID portID u (Fintype.equivFin _)
    (rules₀ u.val) = .unary a _ at hu
  cases hr : rules₀ u.val with
  | truth f => simp only [hr,ruleFactor,reduceCtorEq] at hu
  | unary lane tag =>
    simp only [hr,ruleFactor,Factor.unary.injEq] at hu
    change a < _
    rw [←hu.1]
    exact Fin.isLt _

/-- Appending all count and use bits of this same cell preserves the values
of every marked source. In particular the report read from a pre-call bank
is equal as a full report bundle to the report read from the passing bank. -/
theorem seedUseBundle_append (slot base copies : ℕ) (pre tail : List Bool)
    (extent : base+copies*(W.seedSlab position code siteID edgeID portID c).stride ≤ pre.length) :
    W.seedUseBundle position code siteID edgeID portID channelID groupID c slot base copies (lookup (pre++tail)) =
      W.seedUseBundle position code siteID edgeID portID channelID groupID c slot base copies (lookup pre) := by
  let H := W.seedUseHeader position c slot base copies
  let f := W.seedUseBundle position code siteID edgeID portID channelID groupID c slot base copies
  have same : (f (lookup (pre++tail))).uses=(f (lookup pre)).uses := by
    funext j
    obtain ⟨⟨r₀,i⟩,rfl⟩ := finProdFinEquiv.surjective j
    change (physicalBundle H body₀ rows₀ (lookup (pre++tail))).uses (finProdFinEquiv (r₀,i)) =
      (physicalBundle H body₀ rows₀ (lookup pre)).uses _
    refine (physicalBundle_use H body₀ rows₀ (lookup (pre++tail)) r₀ i).trans (Eq.trans ?_
      (physicalBundle_use H body₀ rows₀ (lookup pre) r₀ i).symm)
    have hr : r₀.val < (positions H.orig rows₀).length := r₀.isLt
    rw [positions_length] at hr
    let k := (selectedWires rows₀)[r₀.val]'(by simpa only [selectedWires_length] using hr)
    have fit := W.seedSelectedWire_lt position code siteID edgeID portID c H.orig ⟨r₀.val,by simpa using hr⟩
    have room := (W.seedSlab position code siteID edgeID portID c).fine_room ⟨k,fit⟩
    have first : H.boxBase+i.val*H.stride+k<pre.length := by
      change k < H.stride at room
      calc
        H.boxBase+i.val*H.stride+k = H.boxBase+(i.val*H.stride+k) := Nat.add_assoc ..
        _ < H.boxBase+(i.val*H.stride+H.stride) := Nat.add_lt_add_left (Nat.add_lt_add_left room _) _
        _ = H.boxBase+(i.val+1)*H.stride := by rw [Nat.succ_mul]
        _ ≤ H.boxBase+H.copies*H.stride := Nat.add_le_add_left (Nat.mul_le_mul_right H.stride i.isLt) _
        _ ≤ pre.length := extent
    change lookup (pre++tail) (H.boxBase+i.val*H.stride+k) = lookup pre (H.boxBase+i.val*H.stride+k)
    simp only [lookup,List.head?_drop,List.getElem?_append_left first]
  exact congrArg (ReportBundle.mk H body₀ (positions H.orig rows₀)) same

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTrackedPowerRead

/-! # Reading an original unary bit through one actual sorted crossing step

The tagged output reads its old bands at their selected cut or hook, inverts the
source's dense cable order and selects the correct child. The input may come from
one particular endpoint of a routed packet. Only incidence words of the chosen
owner site enter the result.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Shortening.Adaptive Packing Packing.Inherited
open PackedHistoryCircuit.Normalized Diagonal.ExternalSew
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0277 (extendWires extendPorts)
open scoped Classical
set_option maxHeartbeats 1800000

variable {D : ℕ} {P : Type} {bits : P → ℕ}

/-- Complete edge and port words used to read one specified physical owner. -/
structure PowerInput (N : Network D P bits) where
  /-- The assigned cable lanes, used at the selected endpoint. -/
  edges : N.Assignment
  /-- The grouped exterior word at each attached port. -/
  ports : Ports bits

/-- Extend the supplied local words at a single host, including one word for each incident
loop. The extension is used solely to evaluate tables at this same host. -/
noncomputable def PowerInput.atHost (N : Network D P bits) (v : N.Site)
    (z : ∀ u : Incident N v, Fin (N.width u.val) → Bool)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) : PowerInput N :=
  ⟨extendWires N v z,extendPorts N v x⟩

variable {Team Param Gadget : Type} [Fintype Team] [Fintype Param] {exp : ℕ}

/-- Evaluate one original binary power slot at its current physical owner. -/
noncomputable def Tracked.powerRead {N : Network D P bits} (t : Tracked Team Param Gadget exp N)
    (w : PowerSlot Team Param exp) (x : PowerInput N) : Bool :=
  N.read t.words.selected x.edges x.ports (t.words.site w) w

/-- The genuine path tally's endpoint-specific selected bit is exactly this local table read. -/
theorem Tracked.localUse_atHost {N : Network D P bits} (t : Tracked Team Param Gadget exp N)
    (w : PowerSlot Team Param exp) (z : PowerSites.LocalEdges N) (x : PowerSites.LocalPorts N) :
    t.words.localUse z x w.1 w.2.1 w.2.2 =
      t.powerRead w (PowerInput.atHost N (t.words.site w) (z _) (x _)) := by
  rcases w with ⟨team,p,j⟩
  let v := t.words.site (team,p,j)
  have hz : (fun u : Incident N v => (PowerInput.atHost N v (z v) (x v)).edges u.val) = z v := by
    funext u k
    simp only [PowerInput.atHost,extendWires,dite_eq_left u.property]
  have hx : (fun u : Attached N v => (PowerInput.atHost N v (z v) (x v)).ports u.val) = x v := by
    funext u k
    simp only [PowerInput.atHost,extendPorts,dite_eq_left u.property]
  exact (congrFun (congrArg₂ (t.words.selected v) hz hx) (team,p,j)).symm

/-- Pull complete words back along the actual storage cable and port maps. -/
def Storage.powerInput {N M : Network D P bits} (store : Storage N M) (x : PowerInput M) : PowerInput N :=
  ⟨store.assignment x.edges,x.ports⟩

theorem Storage.powerRead {N M : Network D P bits} (store : Storage N M) (t : Tracked Team Param Gadget exp N)
    (w : PowerSlot Team Param exp) (x : PowerInput M) :
    (store.tracked t).powerRead w x = t.powerRead w (store.powerInput x) := by
  have h := store.read t.words.selected x.edges x.ports (store.site (t.words.site w))
  rw [store.site.symm_apply_apply] at h
  exact congrFun h w

namespace DenseReplay

variable {m k d d' : ℕ} [NeZero D] {I B K E : Type} [Fintype I] [Fintype B] [Field K] [Field E]
    {child : Fin k → PlacedPack D P bits K I d} (s : Stage m B d' child)
    (input : ∀ j, Tracked Team Param Gadget exp (child j).pack.layout)
    (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)
    (q : s.Index e)

/-- Original sorted input cable words at this chosen inherited site, reconstructed
from the actual cut, hook and residual positions of the selected histogram. -/
noncomputable def cutPowerInput (v : s.input.layout.Site) (x : PowerInput (s.result e q).pack.layout) :
    PowerInput s.input.layout :=
  ⟨extendWires s.input.layout v (oldWireWords e s.input s.label s.perm s.orient (0,false) q x.edges v),x.ports⟩

/-- Undo the first dense save and take exactly the old cables and exterior ports of
the indicated child. -/
noncomputable def childPowerInput (v : (raw child).layout.Site) (x : PowerInput (s.result e q).pack.layout) :
    PowerInput (child v.1).pack.layout :=
  let old := (Storage.dense (raw child).layout s.slot).powerInput (cutPowerInput s e q v x)
  ⟨fun z => old.edges ⟨v.1,z⟩,fun p => old.ports (v.1,p)⟩

/-- The bit read from the selected tagged stage equals the original child's bit on
its physically reassembled old endpoint, for either truth value. -/
theorem stage_power_read (w : PowerSlot (Fin k × Team) Param exp)
    (x : PowerInput (s.result e q).pack.layout) :
    (stageOutput s input e y hy pos q).powerRead w x =
      (input w.1.1).powerRead (w.1.2,w.2) (childPowerInput s e q ⟨w.1.1,(input w.1.1).words.site (w.1.2,w.2)⟩ x) := by
  let v := (ordered s input).words.site w
  let t := (ordered s input).words.selected
  let z := oldWireWords e s.input s.label s.perm s.orient (0,false) q x.edges v
  have hz : (fun u : Incident s.input.layout v => (cutPowerInput s e q v x).edges u.val) = z := by
    funext u j
    simp only [cutPowerInput,extendWires,dite_eq_left u.property,z]
  have h := sewn_table_read e s.input s.label s.perm s.orient (0,false) q t (fun _ _ _ _ => false) x.edges x.ports v
  refine (congrFun h w).trans ?_
  have orderedRead : (ordered s input).powerRead w (cutPowerInput s e q v x) =
      t v z (oldPortWords s.input x.ports v) w := congrArg (fun z' => t v z' (oldPortWords s.input x.ports v) w) hz
  refine orderedRead.symm.trans (((Storage.dense (raw child).layout s.slot).powerRead
    (merged input) w (cutPowerInput s e q v x)).trans ?_)
  simp only [merged,Tracked.powerRead,PowerWords.parallel,Network.read]
  rfl

end DenseReplay
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOuterPowerHosts

/-! # Tracked unary owner addresses on the genuine enriched outer machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedOuterReplay

open Crossing Shortening Adaptive Packing Cover Epoch Epoch.Round PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity Diagonal.ExternalSew
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0277 (sameStorage)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0298 (move)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
universe u

private theorem sameHost {D : ℕ} {P : Type} {bits : P → ℕ} {N M : Network D P bits}
    (h : N = M) (v : N.Site) : (sameStorage h).site v = (Retains.ofEq h).site v := by subst M; rfl

variable {D m start T exp : ℕ} [NeZero D] {K E P Team Param Gadget : Type} [Field K] [Field E]
    [Fintype P] [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

/-- The nested team digits naming the retained owner at an outer level. -/
noncomputable local instance outerHostPowerTeams {n : ℕ} : Fintype (Port (fan S) Team n) := Replay.batchFinite (fan S) Team n

section Step
variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (M : EnrichedOuter.Epoch.{u} deep ht good V w) (c : Fin (fan S) → Admissible good t)
    (tags : ∀ i, Tracked (Port (fan S) Team t) Param Gadget exp (c i).val.pack.layout)

/-- Subdivision preserves each actual slot at the left-summand endpoint of its old host. -/
theorem installed_power_site (i : Fin (fan S)) (w : PowerSlot (Port (fan S) Team t) Param exp) :
    let : Fintype (Port (fan S) P t) := portFintype
    (EnrichedSiteReplay.installed (M.run c) i (tags i)).words.site w =
      (enrichedInstalledHosts (M.run c).flat (M.run c).initialSites (M.run c).originalPack i).site ((tags i).words.site w) := by
  let : Fintype (Port (fan S) P t) := portFintype
  let run := M.run c
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) (run.initialSites i).realizes.symm
  exact (sameHost saved _).trans (congrArg (fun v => (Retains.ofEq saved).site (.inl v)) (sameHost orig _))

/-- The genuine flattened normalized epoch retains the correct original child and unary host. -/
theorem emit_power_site (q : (M.choice c).Index) (w : PowerSlot (Port (fan S) Team (t+1)) Param exp) :
    let : Fintype (Port (fan S) P t) := portFintype
    (emit M y hy pos c tags q).words.site w =
      (enrichedEpochHosts (M.run c) M.saveNames q).site ⟨w.1.1,(tags w.1.1).words.site (w.1.2,w.2)⟩ := by
  let : Fintype (Port (fan S) P t) := portFintype
  let run := M.run c
  have h := DenseReplay.flat_power_site M.F y hy pos (EnrichedSiteReplay.storage M.saveNames) run.flat
    (fun i => EnrichedSiteReplay.installed run i (tags i)) q w
  exact h.trans (congrArg (fun v => (normalizedHosts M.F (namesStorage M.F M.saveNames) run.flat q).site ⟨w.1.1,v⟩)
    (installed_power_site M c tags w.1.1 (w.1.2,w.2)))

end Step

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {width : ℕ → ℕ → ℕ}
    (M : EnrichedOuter.Machine.{0,u} deep good V width)

/-- Owner address of the actual outer transition, transported across its native branch index. -/
theorem advance_power_site (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (tag : ∀ i, Tracked (Port (fan S) Team n) Param Gadget exp (c i).val.pack.layout)
    (q : (M.epoch n c).Index) (w : PowerSlot (Port (fan S) Team (n+1)) Param exp) :
    (advance M y hy pos n c tag q).words.site w =
      (enrichedStepHosts M hn c q).site ⟨w.1.1,(tag w.1.1).words.site (w.1.2,w.2)⟩ := by
  let : Fintype (Port (fan S) P n) := portFintype
  let state := fun a : Admissible good (n+1) => Tracked (Port (fan S) Team (n+1)) Param Gadget exp a.val.pack.layout
  let hosts (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) →
    Retains (parallelPacks fun i => (c i).val.pack).layout (z.term j).val.pack.layout
  have carry {z z' : ProfileSum (Admissible good (n+1))} (he : z=z') (f : ∀ j, state (z'.term j)) (g : hosts z')
      (hf : ∀ j, (f j).words.site w = (g j).site ⟨w.1.1,(tag w.1.1).words.site (w.1.2,w.2)⟩) :
      ∀ j : z.Index, (move (V := state) he.symm f j).words.site w =
        ((Eq.mpr (congrArg hosts he) g) j).site ⟨w.1.1,(tag w.1.1).words.site (w.1.2,w.2)⟩ := by
    subst z'
    exact hf
  have he : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  unfold advance
  rw [dite_eq_left hn]
  exact carry he (emit (M n hn) y hy pos c tag) (enrichedEpochHosts ((M n hn).run c) (M n hn).saveNames)
    (fun q => emit_power_site y hy pos (M n hn) c tag q w) q

variable {Hidden : Type} (bottom : Admissible good 0)
    (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

/-- The host of a power slot after every chosen outer epoch is the genuine retained
leaf host of the same hidden assignment and original parameter/bit. -/
theorem terminal_power_site (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden)
    (w : PowerSlot (Port (fan S) Team T) Param exp) :
    let idx := portEquiv (fan S) Team T w.1
    (terminal M y hy pos bottom base q z).words.site w =
      (enrichedOuterHosts M bottom q).site ⟨idx.1,(base (z idx.1)).words.site (idx.2,w.2)⟩ := by
  let layout := fun (n : ℕ) (c : Admissible good n) => c.val.pack.layout
  let leaf := fun _ : Unit => bottom.val.pack
  have nested (n : ℕ) (hn : n≤T) (q' : (packHistory bottom M.epoch n).Index) (z' : Fin ((fan S)^n) → Hidden)
      (w' : PowerSlot (Port (fan S) Team n) Param exp) :
      let idx := portEquiv (fan S) Team n w'.1
      (Outer.term layout bottom M.epoch base (advance M y hy pos) n z' q').words.site w' =
        (enrichedNestedHosts M bottom n hn q').site ((originalNames leaf n (fun _ => ())).symm
          ⟨idx.1,(base (z' idx.1)).words.site (idx.2,w'.2)⟩) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let h := Nat.lt_of_succ_le hn
      let H := packHistory bottom M.epoch n
      let c := fun j : Fin (fan S) => H.term (q'.1 j)
      let sub := fun j : Fin (fan S) => fun i => z' (copyIndex (fan S) n (j,i))
      let tag := fun j => Outer.term layout bottom M.epoch base (advance M y hy pos) n (sub j) (q'.1 j)
      have hb := advance_power_site y hy pos M n h c tag q'.2 w'
      have hc := ih h.le (q'.1 w'.1.1) (sub w'.1.1) (w'.1.2,w'.2)
      refine hb.trans ((congrArg (fun v => (enrichedStepHosts M h c q'.2).site ⟨w'.1.1,v⟩) hc).trans ?_)
      let orig := originalNames (k := fan S) leaf n (fun _ => ())
      let big := originalNames (k := fan S) leaf (n+1) (fun _ => ())
      let idx := portEquiv (fan S) Team n w'.1.2
      let v : (parallelPacks fun _ : Fin ((fan S)^n) => bottom.val.pack).layout.Site :=
        ⟨idx.1,(base (sub w'.1.1 idx.1)).words.site (idx.2,w'.2)⟩
      let includeSite (z : (parallelPacks fun _ : Fin ((fan S)^n) => bottom.val.pack).layout.Site) :
          (parallelPacks fun _ : Fin ((fan S)^(n+1)) => bottom.val.pack).layout.Site :=
        ⟨copyIndex (fan S) n (w'.1.1,z.1),z.2⟩
      have he : big ⟨w'.1.1,orig.symm v⟩ = includeSite v := congrArg includeSite (orig.apply_symm_apply v)
      exact congrArg (enrichedNestedHosts M bottom (n+1) hn q').site (big.eq_symm_apply.mpr he)
  exact nested T le_rfl q z w

end Diagonal.CellEntries.EnrichedOuterReplay

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNumberedReportUses

/-! # Numbering the original unary occurrences in a processor's assigned cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Shortening.Adaptive DiagonalTallyCellReports
open BorderVNP.Cube.Physical
open scoped Classical

/-- Row-major original leaf and copy labels name precisely one of the
recursive mathematical slots for each grammar parameter and exponent bit. -/
def originalReportSlots {Param : Type} (fan depth copies B : ℕ) :
    Fin copies × (Fin (fan^depth) × (Param × Fin B)) ≃ PowerSlot (Port fan (Fin copies × Unit) depth) Param B where
  toFun z := ((portEquiv fan (Fin copies × Unit) depth).symm (z.2.1,z.1,()),z.2.2)
  invFun i := let old := portEquiv fan (Fin copies × Unit) depth i.1; (old.2.1,old.1,i.2)
  left_inv z := by simp
  right_inv i := by
    rcases i with ⟨t,w⟩
    let index := portEquiv fan (Fin copies × Unit) depth
    change (index.symm ((index t).1,(index t).2.1,()),w) = (t,w)
    have eta : ((index t).1,(index t).2.1,()) = index t := by
      rcases index t with ⟨j,i,⟨⟩⟩
      rfl
    rw [eta,index.symm_apply_apply]

/-- Restrict an enumeration by the current owner while retaining the
independent original copy index. The target owner is checked on every slot. -/
def numberedOwnedSlots {C U V Team : Type*} (slots : C × U ≃ V) (owner : U → Team)
    (current : Team) (readOwner : V → Team) (same : ∀ c u, readOwner (slots (c,u)) = owner u) :
    C × {u // owner u=current} ≃ {i // readOwner i=current} where
  toFun a := ⟨slots (a.1,a.2.val),(same a.1 a.2.val).trans a.2.property⟩
  invFun i := let p := slots.symm i.val; (p.1,⟨p.2,(same p.1 p.2).symm.trans
    ((congrArg readOwner (slots.apply_symm_apply i.val)).trans i.property)⟩)
  left_inv a := by apply Prod.ext <;> simp
  right_inv i := Subtype.ext (slots.apply_symm_apply i.val)

variable {fan T copies R B H U : ℕ} {Param Gadget : Type} [Fintype Param]
    (count : fan^T*copies=R+1) (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U)

local notation "batch" => SewnTape.teamNumber fan T copies R count
local notation "source" => originalReportSlots (Param := Param) fan T copies B
local notation "nums" => numberSlot (b := B) batch param

/-- The actual three-axis numerical encoding used by the residue reader. -/
def numberedOriginalReportSlots :
    Fin copies × (Fin (fan^T) × (Param × Fin B)) ≃ PowerSlot (Fin (R+1)) (Fin H) B :=
  (source).trans nums

/-- Finite enumeration of the native row-major nested batch labels. -/
noncomputable local instance numberedInputTeams {f n c : ℕ} : Fintype (Port f (Fin c × Unit) n) :=
  Replay.batchFinite f (Fin c × Unit) n

variable {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits} {tags : N.Tables (Entry Param Gadget)}
  (words : PowerWords (Port fan (Fin copies × Unit) T) Param Gadget B N tags)
  (z : PowerSites.LocalEdges N) (x : PowerSites.LocalPorts N)
  {l : ReportLayout} (reports : List (ReportCell l))
  (owner : (Fin (fan^T) × (Param × Fin B)) → Fin (R+1)) (current : Fin (R+1))
  (readOwner : PowerSlot (Fin (R+1)) (Fin H) B → Fin (R+1))
  (sourceRows : UseOccurrence reports ≃ Fin copies × {u // owner u=current})
  (same : ∀ c u, readOwner (numberedOriginalReportSlots count param (c,u)) = owner u)

local notation "encoded" => numberedOriginalReportSlots (B := B) count param
local notation "numbered" => words.number batch param scalar

/-- Chronological physical uses, with their processing-team filter, in the
same slot coordinates as the genuinely numbered power tally. -/
noncomputable def numberedReportSource :
    UseOccurrence reports ≃ {i // readOwner i = current} :=
  sourceRows.trans (numberedOwnedSlots encoded owner current readOwner same)

/-- The integer descriptor of each true native use has the numbered grammar
coordinate and exactly the weight of its own physical path bit. -/
theorem numberedReportSource_pair
    (agree : ∀ u : UseOccurrence reports, let a := sourceRows u
      let s := source (a.1,a.2.val)
      occurrencePair reports u = ((param a.2.val.2.1).val,if words.localUse z x s.1 s.2.1 s.2.2 then 2^s.2.2.val else 0))
    (u : UseOccurrence reports) :
    let i := (numberedReportSource count param reports owner current readOwner sourceRows same u).val
    occurrencePair reports u = (i.2.1.val,if (numbered).localUse z x i.1 i.2.1 i.2.2 then 2^i.2.2.val else 0) := by
  let a := sourceRows u
  let w := source (a.1,a.2.val)
  change occurrencePair reports u = ((param w.2.1).val,if (numbered).localUse z x (batch w.1) (param w.2.1) w.2.2 then 2^w.2.2.val else 0)
  rw [PowerWords.number_localUse,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact agree u

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteProfileRouteSources

/-! # Routing sources at the end of the finite processor's actual profile prefix

The copied positive header and the public geometry do not alter the original processor
inputs or broadcast fields. The finite pin initializer writes the prescribed substituted
bank. All 112 ordinary and extended frame fields are read back on this same return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction PackedHistoryCircuit
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0290 (PinClear.read)

variable {R r lit link inner n w o nt ng : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (u : Fin (R+1)) (ext : Exterior R r link → Bool)
variable (ib hb sb header dst : ℕ) (pub : Arg → Word w) (bank : Bank w)
variable (lib : Fin 8 → TeamSite.Macro Q Γ nt ng) (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)
local notation "mac" => TeamSiteEvents.macros lib fuel
local notation "loc" => Wiring.pinLayout G u ib hb sb
local notation "f" => Wiring.transferFrame G u header dst
local notation "fields" => Wiring.processorFields G u (Fin.elim0 : Fin 0 → Bool) ext ib hb sb
local notation "guess" => Pins.extendGuess (noPin G u ib hb sb)

set_option maxRecDepth 4000 in
/-- Obtain the public input tape, actual substitution, broadcast pointer tuple and all
112 scalar fields from the real wide-copy execution and its returning geometry memory. -/
theorem FrontReceipt.route_sources {count pinClock fresh origin : ℕ} {extension : Fin 81 → Word w}
    {bits : List Bool} {words : Fin o → ℕ} {z : Returns profileFront pub mac bank (processorMemory fields w)}
    (receipt : FrontReceipt G u ext ib hb sb header dst pub bank lib ret fuel z count extension bits pinClock fresh origin words)
    (frameEnd : (pub 0).val+112 ≤ dst) (indexStart : dst ≤ ib) (liveStart : dst ≤ hb)
    (endBank : ib+(loc).count ≤ fresh) :
    ProfileRouteInputs fields f pub guess z.val.2.2 ∧
    (∀ i : Fin 31, z.val.2.2 ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
    (∀ i : Fin 81, z.val.2.2 ((pub 0).val+31+i.val) = extension i) := by
  obtain ⟨snap,hs,ready,saved,step,read,_,_,_,core,extended,_,low⟩ := receipt.source
  have binary := (G.broadcast_input u Fin.elim0 ext ib hb sb header dst snap.mem snap.input snap.fit).1
  have copy := ((readBroadcast_test f pub mac _ _ snap.frame snap.fit binary).sound read).2.2
  change readings saved = (f).copied (readings snap.mem) (f).header at copy
  have start : (fields).header.length ≤ (pub 0).val := by
    rw [Pins.ProcessorFields.header_length]
    have stride : (loc).stride = (f).stride := by
      dsimp [Pins.Layout.stride,Pins.Layout.offset,BroadcastFrame.stride,Wiring.pinLayout,Wiring.transferFrame]; omega
    rw [stride]; exact snap.fit.input
  have physical : (fields).ContainsInput saved := by
    intro i hi
    have before : i < (f).dst := by change i < dst; omega
    exact (Fin.ext ((congrFun copy i).trans ((f).copied_before _ _ i before))).trans (snap.input i hi)
  have frame : (f).At (readings pub) (readings saved) := copy.symm ▸ (f).copied_image snap.fit snap.frame _
  have separated : Pins.Separated loc := by
    constructor <;> intro x hx y hy <;> simp_all [Pins.Layout.active,Wiring.pinLayout]
  have inClear : PinClear loc 0 (fields).header.length := ⟨Or.inl (by change 0+_ ≤ ib; omega),Or.inl (by change 0+_ ≤ hb; omega)⟩
  have clear : PinClear loc (pub 0).val 112 := ⟨Or.inl (frameEnd.trans indexStart),Or.inl (frameEnd.trans liveStart)⟩
  have endAddr : (pub 0).val+112 ≤ fresh := frameEnd.trans (indexStart.trans ((Nat.le_add_right ..).trans endBank))
  have input := profileRouteInputs_of_prepared physical frame separated inClear clear
    (start.trans ((Nat.le_add_right ..).trans endAddr)) endAddr endBank low
  have keep (i : ℕ) (hi : i<112) : z.val.2.2 ((pub 0).val+i) = saved ((pub 0).val+i) :=
    (low _ ((Nat.add_lt_add_left hi _).trans_le endAddr)).trans (PinClear.read clear guess saved i hi)
  exact ⟨input,fun i => (keep i.val (by have := i.isLt; omega)).trans (core i),fun i => by
    simpa only [Nat.add_assoc] using (keep (31+i.val) (by have := i.isLt; omega)).trans
      (by simpa only [Nat.add_assoc] using extended i)⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFragmentScatter

/-! # Host-cable scattering preserves the grouped literal and pin memory

The owned endpoint writes only its true crossing-word interval. A grouped
argument lies after that interval in the same cell, or in another disjoint
fixed-stride cell bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses BorderVNP.Cube
open scoped Classical

variable {D R V g C m n : ℕ} (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
    {lp : ℕ → ℕ × ℕ} (place : LivePlacement N cell edgeID portID lp)
    {l : HostScatter.Layout} {mem : ℕ → ℕ} (rows : CableRows N cell edgeID portID l mem)

include place rows in
/-- The original physical cell word of any grouped port lane survives every
owned endpoint store in any prefix of the cable scatter. -/
theorem host_prefix_free_lane (origin stride : ℕ)
    (bases : ∀ c : Fin C, mem (l.cells+2*c.val+1) = origin+c.val*stride)
    (room : ∀ c : Fin C, suppliedSize N cell c ≤ stride) (seen : ℕ) (bound : seen ≤ l.count)
    (a : Σ _ : FreeBlock R V, Fin g) :
    let pos := laneAddress lp a
    let addr := origin+pos.1*stride+pos.2
    l.prefix mem seen addr = mem addr := by
  intro pos addr
  let u := cell (N.attach a.1)
  have atCell : pos.1 = u.val := congrArg Prod.fst (place a.1)
  let capacities := fun i : ℕ => if h : i < C then suppliedSize N cell ⟨i,h⟩ else 0
  have counts (c : Fin C) : capacities c.val = suppliedSize N cell c := by simp [capacities,c.isLt]
  have cap := live_base_fits N cell edgeID portID place capacities counts a.1
  change (lp (a.1.1.val*V+a.1.2.val)).2+g ≤ capacities pos.1 at cap
  rw [atCell,counts] at cap
  have within : pos.2 < stride := (Nat.add_lt_add_left a.2.isLt _).trans_le (cap.trans (room u))
  apply l.prefix_outside
  intro i hi side owned
  let q : Quad := ⟨l.cell mem i side,mem (l.relative+2*i+side.toNat),l.dest mem i side,l.width mem i⟩
  have read : cable l mem side i = some q := ite_eq_right (not_or.mpr ⟨owned.2.1,owned.1⟩)
  obtain ⟨e,_,_,he⟩ := (cable_some_iff rows (hi.trans_le bound) side q).mp read
  let c := endpointCell N cell side e
  let start := endpointRow N cell edgeID portID side e
  have hd := congrArg Quad.source he
  have hw := congrArg Quad.width he
  change l.dest mem i side = mem (l.cells+2*c.val+1)+start at hd
  change l.width mem i = N.width e.val at hw
  rw [bases c] at hd
  change origin+pos.1*stride+pos.2 < l.dest mem i side ∨
    l.dest mem i side+l.width mem i ≤ origin+pos.1*stride+pos.2
  rw [hd,hw,atCell]
  rcases lt_trichotomy c u with less | same | greater
  · have endFits : start + N.width e.val ≤ stride := (endpointRow_fits N cell edgeID portID side e).trans (room c)
    have advance := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt (show c.val < u.val from less))
    rw [Nat.succ_mul] at advance
    exact Or.inr (by omega)
  · have before := endpoint_before_free N cell edgeID portID place side e a.1 same
    change start+N.width e.val ≤ (lp (a.1.1.val*V+a.1.2.val)).2 at before
    have up : (lp (a.1.1.val*V+a.1.2.val)).2 ≤ pos.2 := Nat.le_add_right ..
    rw [same]
    exact Or.inr (by omega)
  · have advance := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt (show u.val < c.val from greater))
    rw [Nat.succ_mul] at advance
    exact Or.inl (by omega)

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFragmentOrder

/-! # The complete physical interval stream in dense cell-argument order

After stable bucketing each selected cell contains exactly the source
crossings, destination crossings, and positive literal or pin pieces of
its own supplied bank, ordered at their genuine dense offsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.Directory BorderVNP.Cube RoutingISA.SparseExterior
open scoped Classical

variable {D C m R r w link V g entries desc : ℕ}
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m)
    (pp lp : ℕ → ℕ × ℕ) (placement : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)
    (supplied : ℕ → ℕ) (counts : ∀ c : Fin C, supplied c.val = suppliedSize N cell c)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    {l : HostScatter.Layout} {mem : ℕ → ℕ} (wires : CableRows N cell edgeID finProdFinEquiv.toEmbedding l mem)
local notation "dir" => freeDirectory R r w link V g entries desc
local notation "base" => fun c => mem (l.cells+2*c+1)
local notation "loads" => Layout.directory (freeDirectory R r w link V g entries desc) pp lp

include placement privateAfter hg room in
private theorem live_placed {q : Quad} (hq : q ∈ liveQuads (dir) pp lp supplied base) :
    ∃ a : FreeBlock R V, let dst := lp (a.1.val*V+a.2.val)
      q.cell = (cell (N.attach a)).val ∧ dst.2 ≤ q.start ∧ q.start+q.width ≤ dst.2+g := by
  obtain ⟨row,hr,hq'⟩ := List.mem_filterMap.mp hq
  obtain ⟨i,hi,hrow,_⟩ := ((dir).mem_directory_iff pp lp row).mp hr
  rw [← hrow] at hq'
  obtain ⟨u,p,f,k,_,rfl'⟩ := retained_live_candidate (dir) pp lp supplied base privateAfter ⟨i,hi⟩ hq'
  rw [rfl'] at hq'
  obtain ⟨site,_,hc,hs,hw,_,hfit⟩ := located_live N cell edgeID lp placement hg room supplied base u p f k hq'
  refine ⟨(u,site),hc,?_,?_⟩
  · rw [placement (u,site),hs]; exact Nat.le_add_right ..
  · rw [placement (u,site),hs,hw]
    change portStart N cell edgeID _ (u,site) rfl+_+_ ≤ portStart N cell edgeID _ (u,site) rfl+g
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left hfit _

include placement privateAfter hg room wires in
private theorem end_before_live (side : Bool) {a b : Quad}
    (ha : a ∈ (List.range l.count).filterMap (cable l mem side))
    (hb : b ∈ liveQuads (dir) pp lp supplied base) (same : a.cell=b.cell) : a.start+a.width ≤ b.start := by
  obtain ⟨i,hi,hq⟩ := List.mem_filterMap.mp ha
  obtain ⟨e,_,_,rfl⟩ := (cable_some_iff wires (List.mem_range.mp hi) side a).mp hq
  obtain ⟨p,hc,hs,_⟩ := live_placed N cell edgeID pp lp placement supplied privateAfter hg room hb
  exact (endpoint_before_free N cell edgeID finProdFinEquiv.toEmbedding placement side e p
    (Fin.ext (same.trans hc))).trans hs

include placement privateAfter hg room wires in
/-- The emitted quadruples in a cell's stable bucket are in the native dense
slab order. Every true cable interval ends before any following live data. -/
theorem stream_ordered (c : ℕ) : (stream l mem supplied loads).Pairwise
    (fun a b => a.cell = c → b.cell = c → a.start+a.width ≤ b.start) := by
  unfold stream
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_append.mpr ⟨cablePass_ordered wires false c,cablePass_ordered wires true c,?_⟩,
    livePass_ordered N cell edgeID pp lp placement supplied base privateAfter hg room c,?_⟩
  · exact fun a ha b hb ac bc => source_dest_ordered wires c ha hb ac bc
  · intro a ha b hb ac bc
    rcases List.mem_append.mp ha with ha | ha
    · exact end_before_live N cell edgeID pp lp placement supplied privateAfter hg room wires false ha hb (ac.trans bc.symm)
    · exact end_before_live N cell edgeID pp lp placement supplied privateAfter hg room wires true ha hb (ac.trans bc.symm)

include placement counts privateAfter hg room wires in
/-- The exact argument of the sparse encoder is ordered and lies within its
real cell's supplied width. In particular an empty cell requires no record. -/
theorem physical_spans_ordered (data : ℕ → ℕ → Bool) (c : Fin C) :
    Ordered (suppliedSize N cell c) 0 (spans (stream l mem supplied loads) data c.val) := by
  apply spans_ordered _ (stream_ordered N cell edgeID pp lp placement supplied privateAfter hg room wires c.val)
  intro q hq hcell
  have endpoint (side : Bool) (hq : q ∈ (List.range l.count).filterMap (cable l mem side)) :
      q.start+q.width ≤ suppliedSize N cell c := by
    obtain ⟨i,hi,hr⟩ := List.mem_filterMap.mp hq
    obtain ⟨e,_,_,he⟩ := (cable_some_iff wires (List.mem_range.mp hi) side q).mp hr
    have atCell : endpointCell N cell side e = c := Fin.ext ((congrArg Quad.cell he).symm.trans hcell)
    rw [he,← atCell]
    exact endpointRow_fits N cell edgeID finProdFinEquiv.toEmbedding side e
  rcases List.mem_append.mp hq with ends | datum
  · rcases List.mem_append.mp ends with h | h
    · exact endpoint false h
    · exact endpoint true h
  · obtain ⟨a,hc,_,hs⟩ := live_placed N cell edgeID pp lp placement supplied privateAfter hg room datum
    have cap := live_base_fits N cell edgeID finProdFinEquiv.toEmbedding placement supplied counts a
    have placed := placement a
    have placeCell : (lp (a.1.val*V+a.2.val)).1 = c.val := (congrArg Prod.fst placed).trans (hc.symm.trans hcell)
    dsimp only at cap
    rw [placeCell,counts] at cap
    exact hs.trans cap

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFundedRawOwner

/-! # The registered owner on the exact routed declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open BorderVNP.Cube Physical Scatter.Assignment

variable {n d blocks b h K s R cells : ℕ} {A : Type*} [Fintype A]
    {label : Fin cells → Label (n+1) d} {recv : A → Fin cells} {amount : A → ℕ}
    {decl : LengthDeclaration n d}

local notation3 (prettyPrint := false) "owns" =>
  greedyOwner (blocks:=blocks) (K:=K) (h:=h) R b s label recv amount

/-- Each original cell lies in the allocated range. The native owner selected
by its decoded label is the greedy owner of the routed selector's chosen axis
when the advertised declaration is the one spelled by that route. -/
theorem fundedOwnerOfRoute {q : NativeAssignments.Routed (b:=b) (s:=s) owns}
    (matched : (Routed.encode owns q).declaration=decl) (c : Fin cells) :
    (if hc : c.val<cells then
      TeamNative.owner R (declarationWeight blocks b K h decl label recv amount) (label ⟨c.val,hc⟩ decl.1).val
     else 0).val = (owns q.1 (label c (chosen b s q.1))).val := by
  simp only [dite_eq_left c.isLt,Fin.eta]
  have same : Routed.trueDeclaration b s q.1 = decl := matched
  exact (congrArg (fun d' : LengthDeclaration n d =>
    (TeamNative.owner R (declarationWeight blocks b K h d' label recv amount) (label c d'.1).val).val) same).symm

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
