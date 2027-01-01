module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0335
public import OAI.Computability.BorderVNP.PlaneProof.S0305
public import OAI.Computability.BorderVNP.PlaneProof.S0394
public import OAI.Computability.BorderVNP.PlaneProof.S0393
public import OAI.Computability.BorderVNP.PlaneProof.S0377

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedSewnTileRoster

/-! # Decoding the six genuine exterior-sewing probes at an original port

Each physical copy contributes the occupied intervals of its tile, in the
tile's original order. The two old offsets are applied separately, first for
the original copy and then for its physical port inside the site's input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.Tile

/-- What one physical fragment contributes at the requested site. -/
def pick {n w : ℕ} (y : Pin n w → Bool) (v : ℕ) (j : Fin n) : Option Interval :=
  if active y j then if (parse y j).site=v then some (parse y j).run else none else none

theorem siteRuns_eq_pick {n w : ℕ} (y : Pin n w → Bool) (v : ℕ) :
    siteRuns v (list y) = (List.finRange n).filterMap (pick y v) := by
  rw [siteRuns,list,List.filterMap_filterMap]
  apply List.filterMap_congr
  intro j _
  cases h : active y j <;> simp [pick,h]

/-- Reading all the reserved addresses once discards only the unused suffix. -/
theorem readSlots {α : Type*} (n : ℕ) (xs : List α) (fits : xs.length≤n) :
    (List.finRange n).filterMap (fun i => xs[i.val]?) = xs := by
  induction n generalizing xs with
  | zero => have h := List.eq_nil_of_length_eq_zero (by omega : xs.length=0); subst xs; rfl
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons a xs =>
      rw [List.finRange_succ]
      rw [List.filterMap_cons_some (b:=a) (by rfl),List.filterMap_map]
      exact congrArg (a::·) (ih xs (by simpa using fits))

/-- Retaining positive members of a list after applying their true interval coordinates. -/
theorem positiveMap {α : Type*} (xs : List α) (f : α → Interval) :
    xs.filterMap (fun a => if 0<(f a).width then some (f a) else none) =
      (xs.map f).filter (fun z => decide (0<z.width)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => by_cases h : 0<(f a).width <;> simp [h,ih]

end Packing.SewnField.Fragment.Tile

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0335 (tile_room)
local notation "room" => tile_room G hV
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {σ : Type*} [Fintype σ] {w : ℕ} (f : Inputs σ (groups*V) (old+4*(R+1)*V) ((R+1)*V) w)
    (x : σ → Bool) (owner : N.Site → ℕ) (cols : TileColumns G hV count N h hg small oldEdge oldPort f x owner)
    (v : N.Site) (a : Attached N v) (i : Fin copies)
local notation "u" => (tm).symm (a.val.1,i)
local notation "tile" => a.val.2
local notation "tileRows" => TileRuns.runs (r:=r) (w:=w₀) u (tile).val hg small
local notation "runspec" => TileRuns.Run R r w₀ link g u (tile).val
local notation "rangeOf" => fragment G hV count N h hg oldEdge oldPort edge port v a i
local notation "shiftRun" => fun q : runspec => atOffset (portStart N oldEdge oldPort v a) (atOffset (i.val*g) (rangeOf q))
local notation "itemAt" => item count u tile old hg small room
local notation "y" => (frame f (slot count old hg small room)).eval x

include cols in
/-- One addressed probe either contributes its authentic shifted interval at
the old site or contributes no output, including the tail of a padded tile. -/
theorem tile_pick (fits : ∀ q : runspec, 0<q.width → f.Fits x (itemAt q)) (requested : ℕ) (j : Fin 6) :
    pick y requested (ordinal R V (u,tile,j)) =
      (tileRows[j.val]?).bind (fun q => if 0<q.width ∧ owner v=requested then some (shiftRun q) else none) := by
  let key := ordinal R V (u,tile,j)
  have sl : slot count old hg small room key = (tileRows[j.val]?).map itemAt := by
    unfold key Fragment.Tile.slot
    rw [Equiv.symm_apply_apply]
  have active := active_iff f (slot count old hg small room) x key
  rw [sl] at active
  change pick y requested key = _
  cases get : tileRows[j.val]? with
  | none =>
    rw [get] at active
    have off : Fragment.active y key = false := Bool.eq_false_iff.mpr (by simpa using active)
    simp [pick,off]
  | some q =>
    rw [get] at sl active
    have enabled : Fragment.active y key = true ↔ 0<q.width := by simpa [item] using active
    by_cases positive : 0<q.width
    · have fields := (parse_eq f (slot count old hg small room) x (by simpa using sl) (fits q positive)).trans
          (tileItem_parsed G hV count N h hg small oldEdge oldPort f x owner v a i cols q positive)
      simp only [pick,enabled.mpr positive,ite_true,fields,Option.bind_some,positive,true_and]
      rfl
    · have off := Bool.eq_false_iff.mpr (fun on => positive (enabled.mp on))
      simp [pick,off,positive]

include cols in
/-- All six probes at an original copy produce exactly its positive
site-local intervals. Filtering at any other site yields the empty list. -/
theorem tile_picks (fits : ∀ q : runspec, 0<q.width → f.Fits x (itemAt q)) (requested : ℕ) :
    (List.finRange 6).filterMap (fun j => pick y requested (ordinal R V (u,tile,j))) =
      if owner v = requested then ((tileRows).map shiftRun).filter (fun z => decide (0<z.width)) else [] := by
  have lookup := readSlots 6 tileRows (TileRuns.runs_length (r:=r) (w:=w₀) u (tile).val hg small)
  simp_rw [tile_pick G hV count N h hg small oldEdge oldPort f x owner cols v a i fits requested]
  rw [← List.filterMap_filterMap,lookup]
  by_cases same : owner v=requested
  · simp only [same,and_true,ite_true]
    refine Eq.trans ?_ (positiveMap tileRows shiftRun)
    apply List.filterMap_congr
    intro q _
    have size : ((shiftRun) q).width=q.width := rfl
    by_cases pos : 0<q.width <;> simp [size,pos]
  · simp [same]

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryOriginalDelivery

/-! # Authentic input-entry addresses for the real cells of the history geometry

Every opaque box occurrence in a real cell has its own original transmission
index. Its destination is the final cell of the retained original host. Both the
injection and this destination equality follow from the selected box roster.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited FrozenTape SiteWords LiveWords

variable {a C cap d t entries : ℕ} {R B U V E : Type}
variable (S : Schema R B) (L : Schema U V) (entry : Fin entries ↪ Fin a) (known : Fin a → List (List Factor))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

local notation3 "G₀" => directory S L (originalBoxes entry known) sh lh priv rep args x y cells off box

/-- Real cell/opaque-box positions, omitting the extra slot used for inactive history rows. -/
abbrev RealOccurrence {n C entries : ℕ} (G : Directory (Fin n) (Fin entries) (C+1)) :=
  Σ c : Fin C, Fin ((G.cellBoxes c.castSucc).filterMap Sum.getRight?).length

/-- Recover the original input row directly from the stable ordinal of the cell's
opaque box. Distinct positions of all real cells have distinct input rows. -/
noncomputable def originalDelivery : RealOccurrence (G₀) ↪ Fin entries :=
  (Fin.castSuccEmb.sigmaMap (fun c => Function.Embedding.refl
    (Fin (((G₀).cellBoxes c.castSucc).filterMap Sum.getRight?).length))).trans
      ((G₀).deliveryEmbedding (original_once S L entry known sh lh priv rep args x y cells off box))

local notation3 "sendRow" => originalDelivery S L entry known sh lh priv rep args x y cells off box

/-- The delivered row number is the private original name at this exact local
position of the actual native box table. -/
theorem originalDelivery_get (z : RealOccurrence (G₀)) :
    sendRow z = (((G₀).cellBoxes z.1.castSucc).filterMap Sum.getRight?).get z.2 :=
  congrArg Prod.snd ((G₀).originalIndex_get ⟨z.1.castSucc,z.2⟩)

/-- Exactly the original entries hosted by this real cell are selected from its
typed box table, including when its other sites carry arbitrary known boxes. -/
theorem originalDelivery_mem (c : Fin C) (j : Fin entries) :
    j ∈ (((G₀).cellBoxes c.castSucc).filterMap Sum.getRight?) ↔ cells (entry j)=c := by
  rw [cell_boxes S L (originalBoxes entry known) sh lh priv rep args x y cells off box c,List.filterMap_flatMap]
  simp only [List.mem_flatMap,originalBoxes_private,Option.mem_toList,owned,List.mem_filter,
    List.mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨host,selected,source⟩
    exact ((entry.injective.isPartialInv j host).mp source) ▸ selected
  · intro selected
    exact ⟨entry j,selected,Function.partialInv_left entry.injective j⟩

/-- The opaque transmission row's genuine retained host is in its receiver cell. -/
theorem originalDelivery_receiver (z : RealOccurrence (G₀)) : cells (entry (sendRow z)) = z.1 := by
  rw [originalDelivery_get]
  exact (originalDelivery_mem S L entry known sh lh priv rep args x y cells off box z.1 _).mp (List.get_mem ..)

/-- Every original input entry occurs at one of the real receiving cells. -/
theorem originalDelivery_surjective : Function.Surjective sendRow := by
  intro j
  let c := cells (entry j)
  have mem := (originalDelivery_mem S L entry known sh lh priv rep args x y cells off box c j).mpr rfl
  obtain ⟨n,hn,hj⟩ := List.getElem_of_mem mem
  exact ⟨⟨c,⟨n,hn⟩⟩,(originalDelivery_get S L entry known sh lh priv rep args x y cells off box _).trans hj⟩

end CellPacketGeometry.History

namespace Diagonal.ExternalSew

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity PhysicalEpochs
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open CellSparse CellPacketGeometry.History
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
    {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{_,u} deep good V w) (bottom : Admissible good 0)
    (q : (packHistory bottom M.epoch T).Index) (dir : Directory.Layout) (count : dir.entries = (fan S)^T*dir.sites)
    (order : Fin dir.sites ≃ bottom.val.pack.layout.Site)

local notation3 "lastState" => ((packHistory bottom M.epoch T).term q).val
local notation3 "original" => originalDescriptionRows M bottom q dir count order

/-- The specific chronological real-cell injection uses the row-major original
bundle/tile directory and the final sparse site numbering of the named execution.
The receiver and the description-payload charge refer to the same retained vertex. -/
theorem originalDescription_delivery {C cap d t : ℕ} {R B U J E : Type}
    (F : Inherited.FrozenTape.Schema R B) (L : Inherited.FrozenTape.Schema U J)
    (known : Fin (shape T).sites → List (List Factor))
    (sh : ∀ r, (F.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
    (x : Inherited.FrozenTape.Pins R B d → Bool) (y : Inherited.FrozenTape.Pins U J t → Bool)
    (cells : Fin (shape T).sites → Fin C) (off box : Fin (shape T).sites → ℕ)
    (base : RecordData bottom.val.pack.layout) (room : ∀ v, dir.description ≤ base.payload v) :
    let entry := (original).trans (lastState).rows.site
    let G := directory F L (originalBoxes entry known) sh lh priv rep args x y cells off box
    let rows := originalDelivery F L entry known sh lh priv rep args x y cells off box
    ∀ z : RealOccurrence G, cells ((lastState).rows.site (original (rows z))) = z.1 ∧
      dir.description ≤ (M.historyFields bottom base T q).payload (original (rows z)) := by
  intro entry G rows z
  exact ⟨originalDelivery_receiver F L entry known sh lh priv rep args x y cells off box z,
    originalDescriptionRows_payload M bottom q dir count order base room (rows z)⟩

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPrepRouteFiber

/-! # The joint route fiber on an actual observed exterior

Read every shared row from the lower symbol's physical destination bank. On
the observed exterior, these row words index all and only the simultaneous
returns of the native route, including slots whose two owners coincide.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w}
    {before : Fin (R+1) → Memory w} {dst ib hb sb : Fin (R+1) → ℕ} {guess : Fin (R+1) → ℕ → Bool}
    {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {a q blocks K h : ℕ}
    {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)

variable (input : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (header : ReturnedHeaders G pin ext L w) (fixed : Block (R+1))
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (regs : Fin (R+1) → Bank w)

private abbrev JointRoutes := ∀ u : Fin (R+1), Returns route (pub u) (mac u) (regs u) (before u)
local notation "Routes" => JointRoutes (pub := pub) (before := before) mac regs

/-- Physical decoder of all the shared words from the actual returned states. -/
def readRouteRows (row : ℕ → TableRow) (g : SharedRows.Layout) (group : Fin q → Fin (R+1))
    (mem : Fin (R+1) → Memory w) (p : Symbols q) : List Bool :=
  receivedWord (mem (group p.val.1)) (g.view p.val.1 p.val.2) (row (sharedIndex g p)).width

private theorem readback {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins) (z : Routes)
    (fr : f.row = row) (returned : ∀ u, (H u).history.val.2 = (z u).val.2) :
    f.receivedRows g group = readRouteRows row g group (fun u => (z u).val.2.2) := by
  funext p
  simp only [ReturnedDelivery.receivedRows,readRouteRows,sharedIndex,fr,
    show (H (group p.val.1)).history.val.2.2 = (z (group p.val.1)).val.2.2 from congrArg Prod.snd (returned _)]

variable (emitted : ∀ u, g.Emitted (src u) (readings (before u))) (fitted : ∀ u, g.Fits w (src u))
    (records : tab.records = g.records) (count : tab.count = g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length = g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)

include input emitted fitted records count dataCount room frame in
private theorem returned_stream (z : Routes) (sched : Fin (R+1) → Memory w)
    (scheduled : ∀ u, ∃ log t, Runs (pub u) (mac u) scheduleTable (regs u) (before u) log t (sched u)) :
    ∀ u, (z u).val.1.flatMap TeamRAM.Event.choices =
      tableChoiceBits (tableRange tab (sched u)) (directoryFrame (pub u) (sched u) 0)
        (assignedShared g (readRouteRows row g group (fun v => (z v).val.2.2))) tab.count := by
  obtain ⟨H,f,ft,fr,fb,real⟩ := exists_delivery_of_routes tab row pub mac regs before _ z input.allocated input.ordered
    input.rowFit input.teams input.widths input.base input.fields input.records dst ib hb sb input.frame input.fit
    input.capacity input.physical input.inputBefore input.written
  have writer : SharedWriters f g src := ⟨fun u => fb ▸ emitted u,fitted,ft ▸ records,ft ▸ count,room⟩
  have reads := readback (g := g) (group := group) mac regs f z fr (fun u => (real u).1)
  intro u
  obtain ⟨es,bank,run⟩ := (real u).2.2.2.2.2.2.1
  obtain ⟨fs,bank',run'⟩ := scheduled u
  have mem := (run.unique_of_deterministic (by decide) run').2.2
  have tape := (real u).2.1.symm.trans (writer.recovered_local_tape frame dataCount u)
  simpa only [reads,TeamHistory.team,(real u).2.2.2.1,(real u).2.2.2.2.1,mem,
    f.fullCount u,ft] using tape

/-- The free row words must fit their declared lengths and place the exact observed
exterior, with all source deliveries, relay copies and padding bits. -/
def RouteWords (raw : Symbols q → List Bool) : Prop :=
  (∀ p, (raw p).length = SharedRows.reserved blocks K h decl p) ∧
    ext = JointHeader.exterior L (JointHeader.observed L ext fixed) (JointHeader.observed_length ..)
      (tab.recordPayload row (G.assignedRows guess D pp lp (fun i => assignedShared g raw i.val)))

set_option maxRecDepth 10000 in
include input header emitted fitted records count dataCount room frame in
/-- An explicit bijection on the full joint native route domain. Its forward
map reads physical destination banks. Its inverse replays every local slot of
each prescribed raw word on its real word-RAM input. -/
noncomputable def SharedRoutePrepared.routeWordsEquiv :
    Routes ≃ {raw : Symbols q → List Bool //
      RouteWords (G := G) (ext := ext) (L := L) (D := D) (pp := pp) (lp := lp) (guess := guess)
        (tab := tab) (row := row) (g := g) (blocks := blocks) (K := K) (h := h) (decl := decl) fixed raw} := by
  let read (z : Routes) := readRouteRows row g group (fun v => (z v).val.2.2)
  have passed (z : Routes) : RouteWords (G := G) (ext := ext) (L := L) (D := D) (pp := pp) (lp := lp)
      (guess := guess) (tab := tab) (row := row) (g := g) (blocks := blocks) (K := K) (h := h)
      (decl := decl) fixed (read z) := by
    obtain ⟨H,f,ft,fr,writer,physical,real⟩ := input.recover header fixed mac regs z emitted fitted records count dataCount room frame
    have rb := readback (g := g) (group := group) mac regs f z fr (fun u => (real u).1)
    refine ⟨fun p => ?_,?_⟩
    · rw [show read z = f.receivedRows g group from rb.symm]
      exact (writer.declaredRows frame p).2.2.1
    · unfold read
      let canonical (t : TableLayout) (rs : ℕ → TableRow) (raw : Symbols q → List Bool) :=
        JointHeader.exterior L (JointHeader.observed L ext fixed) (JointHeader.observed_length ..)
          (t.recordPayload rs (G.assignedRows guess D pp lp (fun i => assignedShared g raw i.val)))
      change ext = canonical f.table f.row (f.receivedRows g group) at physical
      change ext = canonical tab row _
      exact physical.trans (by rw [ft,fr,rb])
  refine Equiv.ofBijective (fun z => ⟨read z,passed z⟩) ⟨?_,?_⟩
  · intro x y eq
    have rx : read x = read y := congrArg Subtype.val eq
    choose es endBank sched runs _cost _rest _image using fun u =>
      scheduleTable_image (pub u) (mac u) (regs u) (before u) tab row input.allocated input.rowFit
        (input.base u) (input.fields u) (input.records u)
    have supplied (u : Fin (R+1)) : ∃ log t, Runs (pub u) (mac u) scheduleTable (regs u) (before u) log t (sched u) := ⟨es u,endBank u,runs u⟩
    have tx := returned_stream input mac regs emitted fitted records count dataCount room frame x sched supplied
    have ty := returned_stream input mac regs emitted fitted records count dataCount room frame y sched supplied
    funext u
    have same : (x u).val.1.flatMap TeamRAM.Event.choices = (y u).val.1.flatMap TeamRAM.Event.choices := by
      rw [tx,ty]
      exact congrArg (fun bs => tableChoiceBits _ _ (assignedShared g bs) _) rx
    obtain ⟨h1,h2,h3⟩ := DiagonalResidueRAM.unique_returns (c := route) (route.program_tag_native (by decide)) (x u).property (y u).property
      (tail := []) (tail' := []) (by simpa using same)
    exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))
  · rintro ⟨raw,hlen,hext⟩
    let high (_ _ : Fin (R+1)) (_ : ℕ) := false
    have checks := (JointHeader.exterior_unique L fixed _ (JointHeader.observed_length ..) high _ ext).mpr hext
    obtain ⟨z,H,f,_ft,fr,_writer,rb,real⟩ := input.realize mac regs emitted fitted records count dataCount room frame raw hlen checks
    exact ⟨z,Subtype.ext ((readback (g := g) (group := group) mac regs f z fr (fun u => (real u).1)).symm.trans rb)⟩

/-- The decoder in the bijection reads exactly the actual returned destination words. -/
theorem SharedRoutePrepared.routeWordsEquiv_apply (z : Routes) :
    (input.routeWordsEquiv header fixed mac regs emitted fitted records count dataCount room frame z).val =
      readRouteRows row g group (fun u => (z u).val.2.2) := rfl

end TeamContraction

end BorderVNP
end Computability
end OAI

end
