module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0542B
public import OAI.Computability.BorderVNP.PlaneProof.S0512
public import OAI.Computability.BorderVNP.PlaneProof.S0515
public import OAI.Computability.BorderVNP.PlaneProof.S0504B
public import OAI.Computability.BorderVNP.PlaneProof.S0544B
public import OAI.Computability.BorderVNP.PlaneProof.S0456B
public import OAI.Computability.BorderVNP.PlaneProof.S0521B
public import OAI.Computability.BorderVNP.PlaneProof.S0485
public import OAI.Computability.BorderVNP.PlaneProof.S0355
public import OAI.Computability.BorderVNP.PlaneProof.S0369
public import OAI.Computability.BorderVNP.PlaneProof.S0446B
public import OAI.Computability.BorderVNP.PlaneProof.S0541
public import OAI.Computability.BorderVNP.PlaneProof.S0547B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalRoutedReceivingOwner

/-! # The signed packet's chosen receiver at the native group RAM

For every true selector tuple, the published cable and delivery table drives
the actual conditional-mean label pass. The selected coordinate and all stored
row lengths are taken from the same broadcast. The numeric team at a cell is
then exactly the owner used by its routed signed report, including empty rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open CubeHeaderInstall CubeArena TeamContraction TeamContraction.JointHeader LocalRow Transmission
open VPVNP.BurstRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0232 (loads_congr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0445B (canonicalRead)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0504B (actualMinimum)
open scoped Classical

variable {D w R : ℕ} {P A : Type} [Fintype A] {bits : P → ℕ} (N : Network D P bits)
    (ar : CubeArena.Layout) (cell : N.Site → Fin ar.cells) (recv : A → Fin ar.cells) (size : A → ℕ)
    {D₀ : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pub : Arg → Word w} {base : ℕ}
    {slotted : Memory w} (f : BroadcastFrame) (old : Fin 81 → Word w)
    (fresh gates outputs width off ell controls : ℕ) (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (G : List Bool) (claims : List (List Bool)) (pad X : ℕ)
    (raw : Broadcast ar.n ar.header.d ar.header.cap)
local notation3 (prettyPrint := false) "mem" => Packing.Directory.ISA.publish slotted (pub 0).val base (D₀.directory pp lp)
local notation3 (prettyPrint := false) "frame" => (pub 0).val
local notation3 (prettyPrint := false) "dir" => LabelIndex.layout frame (readings mem)
variable (room : PinnedRawInput (ar := ar) (D := D₀) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
    f old fresh gates outputs width off ell controls G claims pad raw R X)
local notation3 (prettyPrint := false) "number" => finCongr room.cells.symm
local notation3 (prettyPrint := false) "labels" =>
  meanPackedLabel N cell recv size ((List.finRange (dir).cells).map (number).symm) ar.n ar.header.d
    ((Nat.succ_pos 1).trans_le room.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R ar.b ar.s labels recv size

set_option maxHeartbeats 900000 in
/-- Every receiving cell's physical least-loaded team agrees with the exact signed
source report for the same true routed assignment. The label directory need only
give a placement of the genuine network rows, so unused slots are permitted. -/
theorem pinned_routed_owner_word
    (edgeOrd : N.CrossingEdge cell ↪ Fin (dir).cableCount) (dataOrd : A ↪ Fin (dir).deliveryCount)
    (traffic : RowPlacement (networkRows N cell recv size) (fromTables dir (readings mem) room.labels.endpoints)
      number (edgeOrd.sumMap dataOrd))
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg mem)
    (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owns)
    (spells : (show ar.header.cap=declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s by
      rw [room.geometry]; rfl) ▸ raw = broadcast ar.b ar.s q.1) :
    let axis := Fin.ofNat (ar.n+1) (readCode (ar.n+1) raw.1)
    let input := powerHeaderImage ar f.dst (readings z.val.2.2)
    ∀ c : Fin ar.cells, (ar.receivingOwner frame axis R input c.val).val =
      routedOwnerWord ar owns labels q c.val := by
  intro axis input c
  have pos : 0 < ar.header.d := (by decide : 0 < 2).trans_le room.alphabet
  have cap : ar.header.cap=declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s := by rw [room.geometry]; rfl
  have valid := (actualMinimum q.1 raw cap spells).1
  obtain ⟨ix,counts⟩ := canonicalRead q.1 raw cap spells
  have axisEq : axis = chosen ar.b ar.s q.1 := by
    apply Fin.ext
    exact (Nat.mod_eq_of_lt valid.1).trans ix
  obtain ⟨_,_,out,first,_,_,_,decoded⟩ := labelBoot_pinned pub f ar old fresh gates outputs width off ell
    mac reg mem G claims pad raw room.boot room.geometry room.frameSpace room.copied pos room.blocks
    room.bank room.arena room.labels
  obtain rfl : out=z.val.2.2 := (first.unique_of_deterministic (by decide) z.property).2.2
  obtain ⟨_,endRegs,endMem,_,_,read⟩ := decoded.complete valid
  have alphabetFit : ar.alphabet < 2^w := by
    have big : ar.alphabet ≤ ar.alphabet^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos pos _)
    have h := room.arena
    obtain ⟨_,_,_,_,_,_,_,_⟩ := ar.writer_order
    omega
  let wl := weightLayout ar frame axis.val
  have image := groupImage_pinned pub mac f ar old fresh G.length gates outputs width off ell reg mem room.boot
    z.property room.labels room.arena alphabetFit room.cells pos axis raw (.ofWords endRegs endMem) read
  let decl : LengthDeclaration ar.n ar.header.d := (axis,fun p j => readCode (ar.header.cap+1) (raw.2 p j))
  have weights (j : Fin ar.header.d) :
      wl.weight input j.val = declarationWeight ar.header.blocks ar.b ar.K ar.h decl labels recv size j.val := by
    rw [image.weight_eq j]
    simp only [declarationWeight,dite_eq_left j.isLt,Fin.eta]
    apply congrArg (fun v => TeamNative.scaledWeight (incidentWidth ar.header.blocks ar.K ar.h decl j) v
      (groupRaw (ar.header.blocks*(ar.h*ar.b)) axis j))
    exact directory_incoming_eq N cell recv size number traffic (l := wl) room.cells.symm pos axis j
  have lab : directoryLabel (l := wl) («dir» := dir) (before := readings mem) room.cells.symm pos
      room.labels.endpoints ar.n c = labels c := by
    exact decoded_tableCodes N cell recv size dir (readings mem) room.labels.endpoints number traffic ar.n ar.header.d pos c
  have symbol : wl.symbol input c.val = (labels c axis).val :=
    (image.symbol_eq c).trans (congrArg (fun a : Label (ar.n+1) ar.header.d => (a axis).val) lab)
  have eqDecl : decl = Scatter.Assignment.Routed.trueDeclaration ar.b ar.s q.1 := Prod.ext axisEq counts
  rw [routedOwnerWord_at]
  change (TeamNative.owner R (wl.weight input) (wl.symbol input c.val)).val = _
  rw [symbol,show (labels c axis).val = (labels c (chosen ar.b ar.s q.1)).val by rw [axisEq]]
  apply congrArg Fin.val
  apply congrArg firstMinimum
  apply loads_congr
  intro j hj
  exact (weights ⟨j,hj.trans (labels c (chosen ar.b ar.s q.1)).isLt⟩).trans
    (congrArg (fun z => declarationWeight ar.header.blocks ar.b ar.K ar.h z labels recv size j) eqDecl)

/-- The caller can choose the label and the routed selector before any processor
returns. Its cell ordering is the fixed canonical enumeration of the original
network's cells. Only the physical row placement depends on the returned RAM. -/
theorem pinned_static_owner_word
    (edgeOrd : N.CrossingEdge cell ↪ Fin (dir).cableCount) (dataOrd : A ↪ Fin (dir).deliveryCount)
    (traffic : RowPlacement (networkRows N cell recv size) (fromTables dir (readings mem) room.labels.endpoints)
      number (edgeOrd.sumMap dataOrd))
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg mem)
    (positive : 0 < ar.header.d) :
    let label := meanPackedLabel N cell recv size (List.finRange ar.cells) ar.n ar.header.d positive
    let owner := greedyOwner (blocks := ar.header.blocks) (K := ar.K) (h := ar.h) R ar.b ar.s label recv size
    ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owner,
      (show ar.header.cap=declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s by
        rw [room.geometry]; rfl) ▸ raw = broadcast ar.b ar.s q.1 →
      let axis := Fin.ofNat (ar.n+1) (readCode (ar.n+1) raw.1)
      let input := powerHeaderImage ar f.dst (readings z.val.2.2)
      ∀ c : Fin ar.cells, (ar.receivingOwner frame axis R input c.val).val = routedOwnerWord ar owner label q c.val := by
  have asc {v w : ℕ} (h : v=w) : (List.finRange w).map (finCongr h).symm = List.finRange v := by
    subst w
    simp
  have certified := pinned_routed_owner_word N ar cell recv size f old fresh gates outputs width off ell controls
    mac reg G claims pad X raw room edgeOrd dataOrd traffic z
  have ordering : (List.finRange (dir).cells).map (number).symm = List.finRange ar.cells := asc room.cells.symm
  let result (lab : Fin ar.cells → Label (ar.n+1) ar.header.d) : Prop :=
    ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) (greedyOwner R ar.b ar.s lab recv size),
      (show ar.header.cap=declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s by rw [room.geometry]; rfl) ▸
        raw = broadcast ar.b ar.s q.1 → ∀ c : Fin ar.cells,
      (ar.receivingOwner frame (Fin.ofNat (ar.n+1) (readCode (ar.n+1) raw.1)) R
        (powerHeaderImage ar f.dst (readings z.val.2.2)) c.val).val =
        routedOwnerWord ar (greedyOwner R ar.b ar.s lab recv size) lab q c.val
  have same : labels = meanPackedLabel N cell recv size (List.finRange ar.cells) ar.n ar.header.d positive :=
    congrArg (fun cs => meanPackedLabel N cell recv size cs ar.n ar.header.d positive) ordering
  exact (congrArg result same).mp certified

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSameReportIntervals

/-! # Reindex the physical descriptor, bank and word bounds at the report installer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open DiagonalTallyCellReports
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0453 (from_cells from_bundles)

/-- Transfer the actual source's slot intervals and private-word bound to the
builder's inputs, even if a different tape is installed on its proposed rows. -/
theorem SameReportCells.physicalRoom {l k : ReportLayout} {cs : List (ReportCell l)} {ds : List (ReportCell k)}
    (same : SameReportCells cs ds) {description stride w : ℕ} (intervals : SiteIntervals ds description stride)
    (words : ∀ c∈ds, c.privateWires+c.supplied+c.tailWidth<2^w) :
    SiteIntervals cs description stride ∧ ∀ c∈cs,c.privateWires+c.supplied+c.tailWidth<2^w := by
  obtain ⟨layout,clear⟩ := same
  subst k
  change eraseReportBits cs=eraseReportBits ds at clear
  let rows : ReportAssignments ds := ⟨cs,clear⟩
  let tape := (reportAssignmentEquiv ds).symm rows
  have eq : cellsOfTape ds tape=cs := congrArg Subtype.val ((reportAssignmentEquiv ds).apply_symm_apply rows)
  rw [←eq]
  constructor
  · intro c hc b hb
    obtain ⟨row,hr,i,rfl⟩ := from_cells _ ds 0 hc
    obtain ⟨original,hm,j,rfl⟩ := from_bundles _ row.bundles _ hb
    have seen := intervals row hr original hm
    rw [ReportCell.withTape_tailWidth]
    exact seen
  · intro c hc
    obtain ⟨row,hr,i,rfl⟩ := from_cells _ ds 0 hc
    rw [ReportCell.withTape_tailWidth]
    exact words row hr

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPublishedHostTables

/-! # Authentic host tables on the signed receiving memories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP BurstRAM Crossing Packing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical
open Packing.RoutingOutputs BorderVNP.Cube Cube.Physical Cube.NativeIntervals Cube.HostScatter
open RoutingISA RoutingISA.Evaluator FiniteEvaluator ParseBatchSort PackedHistoryCircuit
open scoped Classical
set_option maxHeartbeats 1000000

variable {D R sz n d k b w geo base gap A : ℕ} {P σ : Type} [Fintype P] [Fintype σ]
    {bits : P → ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)

variable (N : Network D P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin sz) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin n)
    (F : Fields sz task.cube.cables n task.cube.cells d k b σ) {old : Fin dir.entries → Fin sz} {ports : Fin A → Fin n}
    (pub : Fin (R+1) → Arg → Word w) (profile mid out : Fin (R+1) → Memory w)
    (pp lp : Fin (R+1) → ℕ → ℕ × ℕ) (x : Fin (R+1) → σ → Bool)
    (B : Fin (R+1) → BroadcastFrame) {pin : Fin (R+1) → Pins.Layout}
    (fields : ∀ u, Pins.ProcessorFields (pin u)) {guess : Fin (R+1) → ℕ → Bool}
    {input written : Fin (R+1) → ℕ → ℕ} {controls : Fin (R+1) → ℕ}

local notation3 (prettyPrint := false) "frame(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "published(" u ")" => Directory.ISA.publish (mid u) (frame(u)) base (dir.directory (pp u) (lp u))
local notation3 (prettyPrint := false) "pr(" u ")" => privateLayout (frame(u)) geo task.cube.cables task.cube.cells dir.entries dir.description gap

variable (label : Fin task.cube.cells → Label (task.cube.n+1) task.cube.header.d)
    (owners : (Packet task.cube.n task.cube.header.d task.cube.header.blocks → Selector task.cube.n task.cube.K task.cube.h) → Fin task.cube.header.d → Fin (R+1))
    (q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) owners)
set_option quotPrecheck false in
local notation "axis" => chosen task.cube.b task.cube.s q.1
local notation3 (prettyPrint := false) "Cables" => Fintype.card (N.CrossingEdge cell)

/-- Use the actual geometry, returned private slots, published packet, chosen cable rows
and retained host directory. Each team's chooser may return its own enumeration;
strict sparse address order forces the same history-only enumeration on all teams. -/
theorem HostTables.ofPublications
    (rep : ∀ u, Represents N cell aux siteID edgeID portID F (x u)) (ids : ∀ c,(F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (img : ∀ u, Image F old ports (x u) geo (readings (profile u)))
    (place : ∀ u, (pr(u)).Image (readings (profile u)) dir.entries (readings (mid u)))
    (hdr : ∀ u, Header (frame(u)) geo task.cube.cables task.cube.cells dir.entries (readings (profile u)))
    (first : ∀ u, frame(u)+112 ≤ base) (reserve : base+7*dir.candidates ≤ geo)
    (endGeo : geo+5*task.cube.cables ≤ task.cube.header.header)
    (keep : ∀ u, CubeAllocation.HostRetention task.cube (frame(u)) (readings (published(u))) (written u) (readings (out u)))
    (entry : ∀ u, NativeEntry task.cube (frame(u)) (controls u) axis R (input u) (readings (published(u))) (written u))
    (source : ∀ u, ProfileRouteInputs (fields u) (B u) (pub u) (guess u) (published(u)))
    (team : ∀ u,(B u).team=u.val)
    (selected : ∀ u (c : Fin task.cube.cells), (task.cube.receivingOwner (frame(u)) axis R (input u) c.val).val =
      SignedPrep.routedOwnerWord task.cube owners label q c.val)
    (pointer : ∀ u, readings (published(u)) ((frame(u))+72)=task.cube.hostDirectory)
    {original : Fin dir.entries → N.Site}
    (capacity : ∀ c, suppliedSize N cell c+gap+(∑ j,if cell (original j)=c then dir.description else 0) ≤ task.cube.cellStride)
    (il : NativeIntervals.Layout) (count : il.count=task.cube.cables) (hz : task.cube.header.d^(task.cube.n+1)=il.alphabet)
    (scan : Fin (R+1) → ℕ → ℕ)
    (chooser : ∀ u, ∃ (before : ℕ → ℕ) (ord : N.CrossingEdge cell ≃ Fin Cables) (row : Fin Cables ↪o Fin il.count),
      (∀ e, (row (ord e)).val = (edgeID e.val).val) ∧
      PhysicalRows N cell il before ord row Fin.valEmbedding label (productCode task.cube.n task.cube.header.d il.alphabet hz) ∧
      il.Image before il.count (scan u) ∧
      ResidentRows (hostLayout pub out u) il before (scan u) (readings (out u)) task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.K task.cube.s) :
    ∃ (before : Fin (R+1) → ℕ → ℕ) (row : Fin Cables ↪o Fin il.count),
      HostTables (blocks:=task.cube.header.blocks) (b:=task.cube.b) (h:=task.cube.h) (K:=task.cube.K) (s:=task.cube.s)
        N cell edgeID portID il (NativeDemands.cableOrder N cell edgeID) row label axis (owners q.1) Fin.valEmbedding
        pub out task.cube.cellBank task.cube.cellStride before scan hz := by
  classical
  choose before ord row aligned physical interval resident using chooser
  have order (u : Fin (R+1)) : ord u = NativeDemands.cableOrder N cell edgeID :=
    NativeDemands.cableOrder_eq_of_aligned N cell edgeID (ord u)
      ((row u).trans (Fin.castOrderIso count).toOrderEmbedding) (fun e => Fin.ext (aligned u e))
  have rows (u : Fin (R+1)) : row u=row 0 := by
    ext i
    obtain ⟨e,rfl⟩ := (ord u).surjective i
    have h : ord u e=ord 0 e := congrFun (congrArg DFunLike.coe ((order u).trans (order 0).symm)) e
    exact (aligned u e).trans (by rw [h]; exact (aligned 0 e).symm)
  have host (u : Fin (R+1)) : readings (out u) ((frame(u))+72)=task.cube.hostDirectory :=
    ((keep u).open_frame 72 (by decide)).trans (pointer u)
  refine ⟨before,row 0,resident,fun u => ?_,interval,fun u => ?_,fun u c => ?_,fun u => ?_,fun e => ?_,fun u c => ?_,fun c => ?_⟩
  · simpa only [order u,rows u] using physical u
  · have h := (source u).broadcast.1
    have same := (keep u).open_frame 0 (by decide)
    change readings (out u) (frame(u))=u.val
    exact (by simpa only [Nat.add_zero] using same : readings (out u) (frame(u))=readings (published(u)) (frame(u))).trans
      ((by simpa only [frameField,readings,Nat.add_zero] using h : readings (published(u)) (frame(u))=(B u).team).trans (team u))
  · change readings (out u) (readings (out u) ((frame(u))+72)+2*c.val) = _
    obtain ⟨_,_,directory⟩ := (entry u).image
    obtain ⟨_,labels,weights,ownersBefore,pair,hostBefore,_,_⟩ := task.cube.writer_order
    have bound := c.isLt
    have saved := (keep u).tables (task.cube.hostDirectory+2*c.val) (by omega) (by omega)
    have owner := (directory.hostRows c.val bound).1
    rw [host u,saved,Nat.mul_comm 2 c.val,owner,selected u c]
    simp only [SignedPrep.routedOwnerWord,dite_eq_left c.isLt,Fin.valEmbedding_apply]
  · exact CableRows.ofPublished N cell aux siteID edgeID portID F (rep u) ids fieldRoom (img u)
      (pp u) (lp u) (place u) (hdr u) (first u) reserve endGeo (keep u)
  · rw [← order 0]
    exact aligned 0 e
  · change readings (out u) (readings (out u) ((frame(u))+72)+2*c.val+1)=_
    obtain ⟨_,_,directory⟩ := (entry u).image
    obtain ⟨_,labels,weights,ownersBefore,pair,hostBefore,_,_⟩ := task.cube.writer_order
    have bound := c.isLt
    have saved := (keep u).tables (task.cube.hostDirectory+2*c.val+1) (by omega) (by omega)
    rw [host u,saved,Nat.mul_comm 2 c.val,(directory.hostRows c.val bound).2]
  · exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (capacity c))

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOwnedReportExtentRows

/-! # The report extent bound on the native owner's actual cell directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open VPVNP.BurstRAM Packing RoutingISA TypedTaskBuilder
open CellControlRows

/-- Reading the completed cell-control publisher, every reported row has
the stated supply and every owned global cell has an actual report row. -/
theorem directoryCells_published_inputs (d : BundleDirectory.Layout) (rows : CellControlRows.Layout) (l : ReportLayout)
    (home : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)
    (m : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    {w : ℕ} (room : rows.Room w) :
    let cs := directoryCells d rows l home source m counts
    (∀ r∈cs, rows.published m (rows.offsets+2*rows.cables+r.number)=r.supplied) ∧
    ∀ c<rows.cells, rows.published m (rows.banks+2*c)=rows.team → ∃ r∈cs,r.number=c := by
  intro cs
  have kept (c : ℕ) (hc : c<rows.cells) (z : ℕ) (hz : rows.inputs c z) : rows.published m z=m z := by
    have protectedWord := room.inputApart c hc z hz
    have diff : z≠rows.frame+90 := fun eq => protectedWord (.inr (.inr eq))
    rw [CellControlRows.Layout.published,Function.update_of_ne diff, image_outside rows m le_rfl protectedWord]
  constructor
  · intro r hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    let c := globalCell rows.toLayout m j.val
    have hc : c<rows.cells := (global_spec rows.toLayout m j.isLt).1
    exact kept c hc _ (.inr (.inr (.inl rfl)))
  · intro c hc own
    have orig : rows.toLayout.owner m c=rows.team := (kept c hc _ (.inl rfl)).symm.trans own
    let i : Fin (rows.before m rows.cells) := ⟨rows.before m c,rows.toLayout.before_strict m hc orig⟩
    refine ⟨directoryCell d rows l home source m counts (globalCell rows.toLayout m i),List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
    exact global_at rows.toLayout m hc orig

end DiagonalTallyCellReports.ReportDirectory

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Packing FiniteEvaluator BorderVNP.Cube DiagonalTallyAllocation DiagonalTallyCellReports
open ReportDirectory TeamContraction.JointHeader DiagonalResidueRAM Crossing Packing.Inherited Packing.CellAddresses CellSparse
open RoutingISA.Evaluator

variable (t : Layout) {w team frame offsets control live ports bundles b : ℕ}
variable (owner : Fin bundles → Fin t.cube.cells) (source : Fin bundles → ReportBundle)
variable (counts : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {mem : Memory w}

local notation "r" => reportLayout t.before t.after frame control t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation "d" => t.bundleLayout frame control bundles
local notation "rows" => t.controlRows team frame offsets control live ports
local notation "H" => t.openInputs team frame offsets control live ports bundles b owner (ReportBundle.header ∘ source)
local notation "host" => OpenSuffix.hostImage frame (readings mem)
local notation "cs" => directoryCells d rows r owner source (grouped d owner source host) counts

/-- Recover the complete owned roster and every supplied width from the
actual control return on which the next report traversal begins. -/
theorem Layout.signedReport_owned_inputs (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
    (base : (pub 0).val=frame) (ret : Returns SignedPrep.controls pub mac s mem) :
    (∀ r₀∈cs, readings ret.val.2.2 (offsets+2*t.cube.cables+r₀.number)=r₀.supplied) ∧
    ∀ c<t.cube.cells, readings ret.val.2.2 (t.cube.hostDirectory+2*c)=team →
      ∃ r₀∈cs,r₀.number=c := by
  have image := (OpenSuffix.control_return_facts H ready ret).2.2.2
  change readings ret.val.2.2=(rows).published (grouped d owner source (OpenSuffix.hostImage (pub 0).val (readings mem))) at image
  rw [base] at image
  rw [image]
  exact directoryCells_published_inputs d rows r owner source _ counts ready.controls

section Returned

open GeometryAdvice Packing.RoutingOutputs FragmentRows
variable {fresh profile gates outputs bitWidth descriptorColumn : ℕ}
local notation3 (prettyPrint := false) "head₀" => readings pub 0
local notation3 (prettyPrint := false) "origin₀" => Allocation.dest fresh profile gates outputs bitWidth
local notation3 (prettyPrint := false) "tables₀" => bases origin₀ t.cube.cables t.cube.cells bundles
local notation3 (prettyPrint := false) "ctl₀" => controlsBase origin₀ t.cube.cables t.cube.cells bundles ports
local notation3 (prettyPrint := false) "layout₀" => reportLayout t.before t.after head₀ ctl₀ t.p.parameters
  t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "bundle₀" => t.bundleLayout head₀ ctl₀ bundles
local notation3 (prettyPrint := false) "rows₀" => t.controlRows team head₀ (tables₀).ends ctl₀ (tables₀).livePairs ports
local notation3 (prettyPrint := false) "prog₀" => t.openInputs team head₀ (tables₀).ends ctl₀ (tables₀).livePairs ports
  bundles b owner (ReportBundle.header ∘ source)
local notation3 (prettyPrint := false) "cs₀" => directoryCells bundle₀ rows₀ layout₀ owner source
  (grouped bundle₀ owner source (OpenSuffix.hostImage head₀ (readings mem))) counts

/-- Source geometry of an arbitrary returned report run following this
actual control return. The real owned directory supplies both the complete
roster and its widths before any report digits are consumed. -/
theorem Layout.signedReport_task_geometry (ready : OpenSuffix.Ready prog₀ head₀ (readings mem) w)
    (opened : Returns SignedPrep.controls pub mac s mem) {banks : CellBanks.Layout} {q : ReportCursor} {description : ℕ}
    (alloc : ReportAllocation t.before t.after banks layout₀ cs₀ q)
    (seed : PreparedReportInput pub opened.val.2.2 cs₀ q description)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (start : head₀+112 ≤ fresh) (cap : t.cube.cells ≤ t.p.report.cells)
    (total : t.cube.cables*3+(RoutingOutputs.count t.cube.cables t.cube.cells bundles ports+
      ((t.cube.cells+(bundles+t.cube.cells))+(37+(descriptorColumn+2*t.p.padded)))) ≤ outputs)
    (cube : t.cube.header.header=Allocation.stop fresh profile gates outputs bitWidth w)
    (sorted : t.p.sorted=ctl₀+37+descriptorColumn)
    (ranks : (GeometryDirectories.mk t.p.sorted t.p.padded t.p.stops t.p.bundlePayload t.p.bundleInverse).MarkerBounds
      t.cube.cells (readings opened.val.2.2))
    (bank : banks.bankStart=t.cube.cellBank) (stride : banks.stride=t.cube.cellStride) :
    t.SparsePlacement head₀ ctl₀ ∧ TaskSourceGeometry t head₀ (tables₀).ends ctl₀ (readings report.val.2.2) (some team) := by
  obtain ⟨supply,roster⟩ := t.signedReport_owned_inputs owner source counts ready rfl opened
  obtain ⟨tape,rfl⟩ := (reportReturnEquiv seed mac opened.val.2.1).surjective report
  exact reportReturn_task_geometry_owned alloc seed mac opened.val.2.1 tape start cap total cube sorted ranks rfl bank
    stride supply team roster

end Returned
end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalRoutedOriginalOwnerWords

/-! # Original row ownership under a registered change of owner representation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory

/-- The owner word read at every address is determined by its selector,
cell label and owner function. This also covers addresses outside the real
cells when the two routed assignments have differently typed payloads. -/
theorem routedOwnerWord_of_original {a : CubeArena.Layout} {R : ℕ}
    {packetOwner residentOwner :
      (Packet a.n a.header.d a.header.blocks → Selector a.n a.K a.h) → Fin a.header.d → Fin (R+1)}
    {packetLabel residentLabel : Fin a.cells → Label (a.n+1) a.header.d}
    {packet : NativeAssignments.Routed (b:=a.b) (s:=a.s) packetOwner}
    {resident : NativeAssignments.Routed (b:=a.b) (s:=a.s) residentOwner}
    (ownerNames : packetOwner=residentOwner) (labelNames : packetLabel=residentLabel)
    (selector : packet.1=resident.1) :
    routedOwnerWord a packetOwner packetLabel packet=routedOwnerWord a residentOwner residentLabel resident := by
  subst residentOwner
  subst residentLabel
  funext c
  unfold routedOwnerWord
  rw [selector]

/-- Original host observations on the installed owner-word array apply to
the same physical cells when the registered packet uses those owner words. -/
theorem hostedAtOwnerWords {cells sites team : ℕ} {chart : ReportLayout}
    {home : Fin sites → Fin cells} {bundle : Fin sites → ReportBundle}
    {packet resident bank supply width : ℕ → ℕ} {digits : ℕ → Fin chart.gadgets → Fin chart.countWidth → Bool}
    {outcome : Fin sites → Prop}
    (served : ∀ j, (∃ c ∈ sourceCells chart home bundle team resident bank supply width digits,
      c.number=(home j).val) → outcome j) (same : packet=resident) :
    ∀ j, (∃ c ∈ sourceCells chart home bundle team packet bank supply width digits,
      c.number=(home j).val) → outcome j := by
  subst packet
  exact served

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
